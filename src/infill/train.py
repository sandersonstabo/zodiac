import argparse
import math
import os
import time
from pathlib import Path

import numpy as np
import torch
from torch.nn import functional as F

from .corpus import Training, conceal
from .model import Infiller


def batch(rows, rng):
    return tuple(torch.from_numpy(x) for x in conceal(rows, rng))


def error(model, source, target):
    return F.cross_entropy(model(source).flatten(0, 1).float(), target.flatten())


def rate(step, steps, warmup):
    if step <= warmup:
        return step / warmup
    progress = (step - warmup) / (steps - warmup)
    return 0.12 + 0.44 * (1.0 + math.cos(math.pi * progress))


def run(args):
    torch.set_num_threads(args.threads)
    torch.manual_seed(args.seed)
    rng = np.random.default_rng(args.seed)
    validation = np.random.default_rng(args.seed + 1)
    data = Training.read(args.input)
    held = [batch(data.holdout.draw(args.batch, validation), validation) for _ in range(8)]
    model = Infiller(args.width)
    optimizer = torch.optim.AdamW(model.parameters(), lr=args.rate, weight_decay=0.02)
    best = math.inf
    warmup = min(700, max(1, args.steps // 10))
    started = time.monotonic()
    print("step\tseconds\trate\ttraining\tvalidation\tbest", flush=True)
    for step in range(1, args.steps + 1):
        lr = args.rate * rate(step, args.steps, warmup)
        for group in optimizer.param_groups:
            group["lr"] = lr
        pairs = batch(data.draw(args.batch, rng), rng)
        optimizer.zero_grad(set_to_none=True)
        with torch.autocast("cpu", enabled=args.bfloat, dtype=torch.bfloat16):
            loss = error(model, *pairs)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True)
        optimizer.step()
        if step not in (1, 25, 100, args.steps) and step % args.every:
            continue
        model.eval()
        with torch.no_grad():
            value = sum(error(model, *pair).item() for pair in held) / len(held)
        model.train()
        if value < best:
            best = value
            temp = args.output.with_suffix(".next")
            torch.save({"model": model.state_dict(), "width": args.width, "step": step, "loss": best}, temp)
            os.replace(temp, args.output)
        elapsed = time.monotonic() - started
        print(f"{step}\t{elapsed:.3f}\t{lr:.8f}\t{loss.item():.7f}\t{value:.7f}\t{best:.7f}", flush=True)


def options():
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", type=int, default=20261215)
    parser.add_argument("--width", type=int, default=96)
    parser.add_argument("--batch", type=int, default=96)
    parser.add_argument("--rate", type=float, default=0.0014)
    parser.add_argument("--steps", type=int, default=50000)
    parser.add_argument("--every", type=int, default=500)
    parser.add_argument("--threads", type=int, default=3)
    parser.add_argument("--bfloat", action=argparse.BooleanOptionalAction, default=True)
    return parser.parse_args()


if __name__ == "__main__":
    run(options())
