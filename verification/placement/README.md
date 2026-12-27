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
