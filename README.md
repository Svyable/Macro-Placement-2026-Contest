# FalconPlacer

CPU-based macro placer for the [Partcl Macro Placement Challenge](https://github.com/partcleda/macro-place-challenge-2026).

**Avg proxy: 1.4550** on ICCAD04 (17 benchmarks), 0 overlaps, ~3s total runtime.

## Pipeline

```
Stage 1: Bidirectional Force-Directed Overlap Resolution (500 iters)
         Pushes in both x and y simultaneously, weighted by overlap fraction
         Asymmetric 50/50 split per pair — no dimension selection

Stage 2: Selective Small-Macro Patch (if overlaps remain)
         Move only the smaller macro of each overlapping pair
         Spiral search near original position (0.25× size step, 250 rings)

Stage 3: Full Spiral Legalization (defensive fallback)
         Largest-first placement with spiral search from original positions
```

## Key Insight

The force resolver pushes each overlapping pair apart in both dimensions
proportionally: x-push ∝ oy/(ox+oy), y-push ∝ ox/(ox+oy). This avoids the
"equilibrium deadlock" that occurs when a large macro is pinned against the
die edge with competing overlaps in one dimension (ibm06 m34 edge case).

## Requirements

- Python 3.10+
- PyTorch (CPU is sufficient)
- numpy

## Usage

```bash
uv run evaluate /path/to/falcon-placer-submission/placer.py --all
```

## Results

| vs RePlAce | -0.2% |
|------------|-------|
| Overlaps   | 0/17  |
| Runtime    | ~3s   |
