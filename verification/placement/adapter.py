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
