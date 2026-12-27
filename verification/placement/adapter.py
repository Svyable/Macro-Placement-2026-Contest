"""Export the hard-macro prefix using the exact stored binary floating-point values."""
from fractions import Fraction
from math import lcm
import json

def certificate(placement, benchmark):
    n = benchmark.num_hard_macros
    if type(n) is not int or not 0 <= n <= min(len(placement), len(benchmark.macro_sizes)):
        raise ValueError("invalid hard macro count")
    def exact(x):
        if hasattr(x, "item"):
            x = x.item()
        if isinstance(x, bool):
            raise ValueError("numeric coordinate required")
        q = Fraction(x)
        if q < 0:
            raise ValueError("negative coordinate or dimension")
        return q
    W, H = exact(benchmark.canvas_width), exact(benchmark.canvas_height)
    rows = []
    for i in range(n):
        x, y = map(exact, placement[i])
        w, h = map(exact, benchmark.macro_sizes[i])
        rows.append([2*x, 2*y, w, h])
    scale = lcm(W.denominator, H.denominator, *(z.denominator for r in rows for z in r))
    return dict(width=int(W*scale), height=int(H*scale),
                boxes=[[int(z*scale) for z in r] for r in rows])

if __name__ == "__main__":
    import sys
    from types import SimpleNamespace
    case = json.load(sys.stdin)
    print(json.dumps(certificate(case["placement"], SimpleNamespace(**case["benchmark"]))))


def plan(width, height, sizes, horizontal, vertical):
    """Order oriented pairs for the Lean compact command. IDs are zero based."""
    from graphlib import TopologicalSorter
    def order(edges):
        graph = TopologicalSorter()
        arcs = []
        for a, b in edges:
            if any(type(i) is not int or not 0 <= i < len(sizes) for i in (a,b)):
                raise ValueError("invalid index")
            graph.add(b, a)
            arcs.append((a,b))
        rank = {v:i for i,v in enumerate(graph.static_order())}
        return sorted(arcs, key=lambda e: -rank[e[1]])
    return dict(width=width, height=height, sizes=sizes,
                horizontal=order(horizontal), vertical=order(vertical))


def learn_conflict(widths, limit, arcs, branches):
    """Extract an inclusion-minimal one-axis conflict. Send to Lean before pruning."""
    from graphlib import TopologicalSorter, CycleError
    widths = list(widths)
    if any(type(w) is not int or w <= 0 for w in widths) or type(limit) is not int or limit < 0:
        raise ValueError("expected positive sizes and a nonnegative limit")
    core = list(dict.fromkeys(map(tuple, arcs)))
    for a,b in core:
        if any(type(i) is not int or not 0 <= i < len(widths) for i in (a,b)):
            raise ValueError("invalid index")

    def try_fit(edges):
        parents = {i:[] for i in range(len(widths))}
        for i,j in edges:
            parents[j].append(i)
        pos = [0]*len(widths)
        try:
            order = list(TopologicalSorter(parents).static_order())
        except CycleError:
            return None, edges
        for j in order:
            pos[j] = max((pos[i]+widths[i] for i in parents[j]),default=0)
        rank = {i:r for r,i in enumerate(order)}
        fits = all(x+w <= limit for x,w in zip(pos,widths))
        return pos if fits else None, sorted(edges,key=lambda e:-rank[e[1]])

    if try_fit(core)[0] is not None:
        return None
    for e in core.copy():
        smaller = [f for f in core if f!=e]
        if try_fit(smaller)[0] is None:
            core = smaller
    _,core = try_fit(core)
    repairs = [try_fit([f for f in core if f!=e])[0] for e in core]
    return dict(widths=widths,limit=limit,core=core,repairs=repairs,branches=branches)
