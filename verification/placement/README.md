# Center-coordinate certificate

Run the Python adapter on JSON with placement and benchmark fields. The latter supplies
num_hard_macros, macro_sizes, canvas_width and canvas_height. Alternatively call
certificate(placement, benchmark) on the existing tensors. Pipe one JSON line to
lean --run Main.lean with Center.olean on LEAN_PATH. Exit codes 0, 1 and 2 mean pass,
geometric failure and malformed checker input.

The adapter scales exact stored binary values to a common integral grid. The checker tests
the hard prefix for positive area, chip bounds and pairwise separation. Contact is legal.
This checks an exact mathematical model. Rounded floating-point computations may disagree.
Fixed locations, soft macros, routing and objective values require separate checks.
Adapter.lean proves a chain bound using CSLib's Relation.RelatesInSteps.

## Constructing tiny test layouts

Run lean --run Main.lean solve on {"width":3,"height":1,"boxes":[[1,1],[2,1]]}.
Here rows are sizes. Success prints rows [2*x,2*y,width,height] in input order.
UNSAT means no layout exists on this doubled grid with these orientations.
Center.layouts_iff proves completeness by enumerating every center and pruning
illegal suffixes. The reference implementation materializes all solutions and
takes exponential space in the worst case. Use only on tiny trusted instances.
Do not feed it grids obtained by scaling arbitrary floating-point tensors.

## Polynomial reconstruction for fixed orientations

Use adapter.plan(width,height,sizes,horizontal,vertical) and pipe its JSON to
lean --run Main.lean compact. Each arc [i,j] places i left of j or below j
respectively. The adapter sorts each DAG independently by decreasing destination
rank. Lean checks this dependency order (tail first), indices and final geometry.
Output follows the solve convention. Exit 2 rejects malformed orders or indices.
Exit 1 means the reconstructed layout failed geometry. For a complete certificate
with positive sizes and at least one oriented arc per pair, a failure rules out
that fixed orientation. Incomplete certificates may still succeed, but failure
then says nothing about possible placements using extra arcs.

compact_respects and compact_le give the componentwise least nonnegative
lower-left coordinates. fits_iff characterizes fixed-axis feasibility and
place_separate connects each oriented pair to rectangle separation. quadratic
bounds table-build probes by E(E-1) for E arcs on one axis. Order checks take
O(E²) comparisons, final lookups O(nE), and geometry O(n²) for n boxes,
counting integer operations. The search for orientations remains separate.

## Learning a conflict

For one axis, pass positive sizes, a bound, directed arcs and candidate branches
to learn_conflict. It returns None for a feasible system, otherwise a certificate
for lean --run Main.lean prune. The Lean checker proves an overflow or strict
cycle, checks a feasible coordinate vector after each deletion, then returns only
branches missing at least one core edge. An oversized item yields the empty core.
The certified core is inclusion-minimal. Its cardinality can depend on deletion
order. Reuse only on the same axis with the same sizes, IDs and limit. A retained
branch can still fail another constraint.

## Backjumping and global replay

search(width,height,sizes) returns (command, payload, counters). Pass the JSON
payload to lean --run Main.lean with that command. Only accept exit code zero.
compact reconstructs a checked layout. refute checks every learned conflict on
the doubled grid and replays a four-way split for every unordered pair.
Center.jump validates skipping any suffix when an earlier conflict already
applies. Center.open_of_layout proves every feasible assignment leaves an open
leaf under any sound database. A closed replay therefore rules out all layouts
of these fixed sizes and orientations of the boxes (no rotations).
The Python search combines child explanations and skips unrelated decisions.
Lean rechecks global coverage independently of that heuristic. The worst-case
tree remains exponential. Use small trusted instances.

## Area certificates and first-pair symmetry

area_certificate(width,height,boxes) builds a certificate for the area command,
using the same doubled center rows as the geometry checker. Lean validates the
witness and refutes the tallest strictly cheaper height at every smaller positive
integer width. A half turn reverses both directions, so only two first-pair
branches need replay. The lower bound covers positive integer canvases and
fixed dimensions, with no per-box rotations. There can be many cuts when the
grid is fine. Use small inputs. A Python None supplies no certified conclusion.
