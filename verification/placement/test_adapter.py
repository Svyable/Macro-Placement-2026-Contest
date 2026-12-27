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

from adapter import plan

def compact(q,code=0):
    p = subprocess.run(['lean','--run','Main.lean','compact'],
        input=json.dumps(q)+'\n',text=True,capture_output=True)
    assert p.returncode==code,(p.stdout,p.stderr)
    if not code: return json.loads(p.stdout)

q=plan(4,3,[[2,2],[2,1],[2,2]],[(0,1),(0,2)],[(1,2)])
assert compact(q)==[[2,2,2,2],[6,1,2,1],[6,4,2,2]]
compact(dict(q,width=3),1)
compact(dict(q,horizontal=[[0,1],[1,0]]),2)
compact(dict(q,horizontal=[]),1)
n=128
chain=plan(n,1,[[1,1]]*n,[(i,i+1) for i in range(n-1)],[])
assert compact(chain)[-1]==[2*n-1,1,1,1]

from adapter import learn_conflict

def prune(q,code=0):
    p = subprocess.run(['lean','--run','Main.lean','prune'],
        input=json.dumps(q)+'\n',text=True,capture_output=True)
    assert p.returncode==code,(p.stdout,p.stderr)
    if not code: return json.loads(p.stdout)

path=[[0,1],[1,2]]
extra=path+[[0,2]]
q=learn_conflict([2,2,2],5,extra,[extra,path,path[:1],[]])
assert len(q['core'])==2 and prune(q)==[path[:1],[]]
prune(dict(q,repairs=[[0]*3]*2),1)
cycle=path+[[2,0]]
assert prune(learn_conflict([1]*3,10,cycle,[cycle,path]))==[path]
assert prune(learn_conflict([3],2,[],[[],[]]))==[]
assert learn_conflict([2]*3,6,path,[]) is None

from adapter import search
def replay(q,code):
    p = subprocess.run(['lean','--run','Main.lean','refute'],
        input=json.dumps(q)+'\n',text=True,capture_output=True)
    assert p.returncode==code,(p.stdout,p.stderr)
    if not code: assert p.stdout.strip()=='UNSAT'

mode,q,stats=search(3,2,[(1,1),(2,2),(2,1)])
assert mode=='refute' and stats['jumps']>0
replay(q,0)
replay(dict(q,dx=[]),1)
replay(dict(q,dx=[[]]),1)
mode,q,_=search(3,2,[(1,1),(2,2),(1,1)])
assert mode=='compact' and len(compact(q))==3

from adapter import area_certificate
def check_area(q,code):
    p=subprocess.run(['lean','--run','Main.lean','area'],input=json.dumps(q)+'\n',
                     text=True,capture_output=True)
    assert p.returncode==code,(p.stdout,p.stderr)
    if code==0: assert int(p.stdout)==10
boxes=[[2,2,2,2],[6,2,2,2],[9,1,1,1]]
cert=area_certificate(5,2,boxes)
check_area(cert,0)
check_area(dict(cert,cuts=cert['cuts'][1:]),1)
assert area_certificate(4,3,[[2,2,2,2],[6,2,2,2],[1,5,1,1]]) is None
