import torch
from torch import nn
from torch.nn import functional as F


class Context(nn.Module):
    def __init__(self, width, dilation):
        super().__init__()
        self.distance = dilation
        self.normalize = nn.LayerNorm(width)
        self.expand = nn.Linear(3 * width, 2 * width)
        self.contract = nn.Linear(2 * width, width)
        self.dropout = nn.Dropout(0.08)

    def forward(self, x):
        h = self.normalize(x)
        d = self.distance
        padded = F.pad(h, (0, 0, d, d))
        joined = torch.cat((padded[:, : -2 * d], h, padded[:, 2 * d :]), dim=2)
        return x + self.dropout(self.contract(F.silu(self.expand(joined))))


class Infiller(nn.Module):
    def __init__(self, width):
        super().__init__()
        self.input = nn.Embedding(28, width)
        self.layers = nn.Sequential(*(Context(width, d) for d in (1, 1, 2, 4, 8, 16, 4, 2, 1)))
        self.output = nn.Sequential(nn.LayerNorm(width), nn.Linear(width, 26))

    def forward(self, x):
        return self.output(self.layers(self.input(x)))

    @staticmethod
    def load(path):
        state = torch.load(path, map_location="cpu", weights_only=True)
        network = Infiller(state["width"])
        network.load_state_dict(state["model"])
        network.eval()
        return network
