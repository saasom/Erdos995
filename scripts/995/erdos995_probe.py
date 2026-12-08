#!/usr/bin/env python3
"""Finite dyadic dilate sums. Run MODE --help for stage parameters.

One pseudorandom binary expansion per sample. A slot contains D bits, where
D is the largest marker depth. Dilation by 2**(D*m) shifts by m slots.
CSV reports all trial endpoints, with signed maxima over sampled alphas.
"""

import argparse
import csv
import math
import random
import sys
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Block:
    offset: int
    width: int
    depth: int
    energy: Fraction

    @property
    def probability(self):
        return Fraction(1, 2**self.depth)

    @property
    def height(self):
        p = self.probability
        return math.sqrt(self.energy / (self.width * p * (1 - p)))


@dataclass(frozen=True)
class Trial:
    stage: int
    start: int
    length: int


def layout(mode, specs):
    blocks, trials = [], []
    offset = 0
    last_end = 0
    for stage, (budget, shape, first, count) in enumerate(specs, 1):
        energy = Fraction(budget)
        shape, first, count = map(int, (shape, first, count))
        if min(energy, shape, first, count) <= 0:
            raise ValueError("all stage parameters must be positive")
        longest = first << (count - 1)
        width, depth = (shape, 1) if mode == "erdos" else (2 * longest, shape)
        if width < longest:
            raise ValueError("the sign window must cover the longest trial")
        block = Block(offset, width, depth, energy)
        blocks.append(block)
        # In slot coordinates this gives the Er49d starts (2t-1)v.
        # Translate the stage if necessary to keep the exponents increasing.
        v = offset + width
        shift = max(0, last_end + 1 - v)
        for t in range(count):
            start = shift + (2 * t + 1) * v
            length = first << t
            trials.append(Trial(stage, start, length))
            last_end = start + length - 1
        offset = v
    return blocks, trials


def terms(blocks, trial):
    """Aggregate coinciding slots, keeping the marker depth for each block."""
    for block in blocks:
        h = block.height
        for j in range(block.width + trial.length - 1):
            multiplicity = min(j + 1, block.width, trial.length,
                               block.width + trial.length - 1 - j)
            yield (trial.start + block.offset + j, block.depth, h * multiplicity)


def prefix_variances(forms, depth):
    """Variance of each S_N from the nested indicators on each shared slot."""
    weights = {}
    variance = 0.0
    variances = []
    for form in forms:
        for slot, threshold, w in form:
            p = threshold / (1 << depth)
            old = weights.setdefault(slot, {})
            # Different slots are independent. On one slot P(A and B)=min(p,q).
            cross = math.fsum(v * (min(p, q) - p * q) for q, v in old.items())
            variance += w * w * p * (1 - p) + 2 * w * cross
            old[p] = old.get(p, 0.0) + w
        variances.append(variance)
    return variances


def probe(blocks, trials, samples, seed, stream):
    rng = random.Random(seed)
    depth = max(b.depth for b in blocks)
    # Compile the linear forms once. Sample shared positions just once per x.
    slot_indices = {}
    forms = []
    for trial in trials:
        form = []
        for pos, d, weight in terms(blocks, trial):
            i = slot_indices.setdefault(pos, len(slot_indices))
            form.append((i, 1 << (depth - d), weight))
        forms.append(form)
    floor_cost = math.fsum(b.height * float(b.width * b.probability) for b in blocks)
    squared = [0.0] * len(trials)
    maxima = [-math.inf] * len(trials)
    crossings = [0] * len(trials)
    for _ in range(samples):
        slots = [rng.getrandbits(depth) for _ in slot_indices]
        total = 0.0
        n = 0
        for i, (trial, form) in enumerate(zip(trials, forms)):
            signal = math.fsum(w for j, threshold, w in form if slots[j] < threshold)
            total += signal - trial.length * floor_cost
            n += trial.length
            avg = total / n
            squared[i] += avg * avg
            maxima[i] = max(maxima[i], avg)
            if n >= 3 and avg > math.sqrt(math.log(math.log(n))):
                crossings[i] += 1

    variances = prefix_variances(forms, depth)
    out = csv.writer(stream, lineterminator="\n")
    out.writerow(("stage", "length", "N", "log2_first_dilate", "block_width",
                  "block_depth", "block_energy", "total_L2_squared", "law_rms_avg", "rms_avg",
                  "max_avg", "max_over_sqrt_loglog", "max_over_sqrt_log",
                  "samples_above_sqrt_loglog", "samples"))
    norm2 = sum(b.energy for b in blocks)
    n = 0
    for i, trial in enumerate(trials):
        n += trial.length
        b = blocks[trial.stage - 1]
        peak = maxima[i]
        out.writerow((trial.stage, trial.length, n, depth * trial.start, b.width,
                      b.depth, b.energy, norm2, math.sqrt(variances[i]) / n,
                      math.sqrt(squared[i] / samples),
                      peak, peak / math.sqrt(math.log(math.log(n))) if n >= 3 else "",
                      peak / math.sqrt(math.log(n)) if n > 1 else "",
                      crossings[i] if n >= 3 else "", samples))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    for mode, shape in (("erdos", "WIDTH"), ("spike", "DEPTH")):
        p = modes.add_parser(mode)
        p.add_argument("--stage", action="append", nargs=4, required=True,
                       metavar=("ENERGY", shape, "FIRST_LENGTH", "TRIALS"),
                       help="repeat to add blocks; ENERGY is an exact fraction")
        p.add_argument("--samples", required=True, type=int)
        p.add_argument("--seed", required=True, type=int)
    args = parser.parse_args()
    try:
        if args.samples <= 0:
            raise ValueError("samples must be positive")
        blocks, trials = layout(args.mode, args.stage)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    probe(blocks, trials, args.samples, args.seed, sys.stdout)


if __name__ == "__main__":
    main()
