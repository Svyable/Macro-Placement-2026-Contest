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


def search(width, height, sizes, symmetric=False):
    """Conflict-directed search. Return a Lean command, its input and search counters."""
    from itertools import combinations
    sizes = [tuple(s) for s in sizes]
    if any(len(s)!=2 for s in sizes):
        raise ValueError("two dimensions required")
    pairs = list(combinations(range(len(sizes)),2))
    dims = [[s[a] for s in sizes] for a in range(2)]
    limits = [width,height]
    db = [[],[]]
    trail = [[],[]]
    stats = dict(nodes=0,jumps=0,hits=0)
    solution = None

    def visit(depth):
        nonlocal solution
        stats['nodes'] += 1
        for a in range(2):
            for core in db[a]:
                if all(e in trail[a] for e in core):
                    stats['hits'] += 1
                    return {(a,e) for e in core}
            bad = learn_conflict(dims[a],limits[a],trail[a],[])
            if bad is not None:
                db[a].append(bad['core'])
                return {(a,e) for e in bad['core']}
        if depth == len(pairs):
            solution = plan(width,height,sizes,*trail)
            return None
        i,j = pairs[depth]
        reason = set()
        choices = [(0,(i,j)),(0,(j,i)),(1,(i,j)),(1,(j,i))]
        if symmetric and depth==0:
            choices=choices[::2]
        for a,e in choices:
            trail[a].append(e)
            fail = visit(depth+1)
            trail[a].pop()
            if fail is None:
                return None
            if (a,e) not in fail:
                stats['jumps'] += 1
                return fail
            reason.update(fail-{(a,e)})
        return reason

    if visit(0) is None:
        return 'compact',solution,stats
    return 'refute',dict(width=width,height=height,sizes=sizes,dx=db[0],dy=db[1],symmetric=symmetric),stats


def area_certificate(width,height,boxes):
    """Prove a candidate optimal on positive integer canvases or return None."""
    sizes=[row[2:] for row in boxes]
    cuts=[]
    for w in range(1,width*height):
        mode,q,_=search(w,(width*height-1)//w,sizes,symmetric=True)
        if mode!='refute':
            return None
        cuts.append(q)
    return dict(width=width,height=height,boxes=boxes,cuts=cuts)
