from adapter import certificate
from types import SimpleNamespace
import json, subprocess
b = SimpleNamespace(canvas_width=3,canvas_height=1,num_hard_macros=2,
                    macro_sizes=[[1,1],[2,1]])
for x,code in [(2,0),(1.9999999999999998,1),(2.25,1)]:
    c = certificate([[0.5,0.5],[x,0.5]],b)
    assert subprocess.run(['lean','--run','Main.lean'],input=json.dumps(c)+'\n',text=True).returncode == code

def solve(w,h,sizes):
    p = subprocess.run(['lean','--run','Main.lean','solve'],
        input=json.dumps(dict(width=w,height=h,boxes=sizes))+'\n',
        text=True,capture_output=True)
    if p.returncode==1 and p.stdout.strip()=='UNSAT':
        return None
    p.check_returncode()
    result=json.loads(p.stdout)
    assert [b[2:] for b in result]==sizes
    return result

assert solve(3,1,[[1,1],[2,1]]) in ([[1,1,1,1],[4,1,2,1]],[[5,1,1,1],[2,1,2,1]])
assert solve(3,3,[[2,2],[2,2]]) is None  # area fits, geometry fails
assert solve(0,0,[])==[]
