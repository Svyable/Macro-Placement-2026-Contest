from adapter import certificate
from types import SimpleNamespace
import json, subprocess
b = SimpleNamespace(canvas_width=3,canvas_height=1,num_hard_macros=2,
                    macro_sizes=[[1,1],[2,1]])
for x,code in [(2,0),(1.9999999999999998,1),(2.25,1)]:
    c = certificate([[0.5,0.5],[x,0.5]],b)
    assert subprocess.run(['lean','--run','Main.lean'],input=json.dumps(c)+'\n',text=True).returncode == code
