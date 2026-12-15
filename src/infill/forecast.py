import numpy as np

from .context import close_context, combined, neighborhood, normalized, table


class Network:
    def __init__(self, path, threads):
        import torch
        from .model import Infiller
        torch.set_num_threads(threads)
        self.network = Infiller.load(path)
        self.torch = torch

    def predict(self, inputs, positions):
        torch = self.torch
        if not np.all(inputs[np.arange(len(inputs)), positions] == 26):
            raise ValueError("Target letter must be hidden")
        chunks = []
        with torch.inference_mode():
            for start in range(0, len(inputs), 256):
                rows = inputs[start : start + 256]
                loc = positions[start : start + len(rows)]
                raw = self.network(torch.as_tensor(rows, dtype=torch.int64))
                selected = raw[torch.arange(len(rows)), torch.as_tensor(loc)]
                chunks.append(torch.softmax(selected.double(), dim=-1).numpy())
        return np.concatenate(chunks)


class Predictions:
    def __init__(self, directory, network=None):
        self.directory = directory
        self.general = combined(directory)
        self.writer = 0.75 * self.general + 0.25 * table(directory, "author")
        self.source = ""
        self.paired = None
        self.network = network

    def peer(self, source):
        if source not in ("z408", "z340"):
            return None
        if self.source != source:
            other = "z408" if source == "z340" else "z340"
            self.paired = 0.9 * self.writer + 0.1 * table(self.directory, other)
            self.source = source
        return self.paired

    def distributions(self, inputs, positions, source):
        local = neighborhood(inputs, positions)
        base = close_context(self.general, local)
        if self.network is None:
            yield "letters", np.broadcast_to(normalized(self.general[0].astype(np.float64)), base.shape)
            prefix = "counts"
            guess = base
        else:
            prefix = "infill"
            guess = self.network.predict(inputs, positions)
        yield prefix, guess
        writer = close_context(self.writer, local)
        yield prefix + "_writer", normalized(guess * writer / base)
        paired = self.peer(source)
        if paired is not None:
            yield prefix + "_peer", normalized(guess * close_context(paired, local) / base)

    def predict(self, inputs, positions, source, adjustment):
        local = neighborhood(inputs, positions)
        if self.network is not None:
            guess = self.network.predict(inputs, positions)
            if adjustment == "general":
                return guess
        weights = {"general": self.general, "writer": self.writer, "peer": self.peer(source)}
        model = weights[adjustment]
        if model is None:
            raise ValueError("No opposite solution for source")
        output = close_context(model, local)
        if self.network is None:
            return output
        return normalized(guess * output / close_context(self.general, local))
