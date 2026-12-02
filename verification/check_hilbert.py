from collections import Counter
from fractions import Fraction
from itertools import product
from functools import lru_cache

def norm(a,b,p):
    z=a or b
    if p:
        inv=pow(z,-1,p)
        return a*inv%p,b*inv%p
    return Fraction(a,z),Fraction(b,z)

def degree_formula(f,p,u,v,D):
    a,b,c,d=f
    def window(x,y,s):
        if D<s: return None
        lines=[]
        for i in range(D):
            lines.append(norm(x,y,p))
            x,y=b*x-a*y,d*x-c*y
            if p: x,y=x%p,y%p
        g=Counter(lines[:s])
        for start in range(1,D-s+1): g &= Counter(lines[start:start+s])
        return g
    A=window(1,0,u); B=window(0,1,v)
    def size(H): return max(0,D+1-sum(H.values())) if H is not None else 0
    return D+1-size(A)-size(B)+size(A|B if A is not None and B is not None else None)

@lru_cache(maxsize=None)
def presentation(d,u,v):
    valid=set()
    for i in range(1<<d):
        w=f'{i:0{d}b}' if d else ''
        if '0'*u not in w and '1'*v not in w: valid.add(i)
    rows=[]
    for l in range(d-1):
        r=d-l-2
        for prefix in range(1<<l):
            for suffix in range(1<<r):
                rows.append([(index,prefix<<(r+2)|index<<r|suffix) for index in range(4) if (prefix<<(r+2)|index<<r|suffix) in valid])
    return len(valid),rows

def word_dimension(f,p,u,v,d):
    cols,rows=presentation(d,u,v)
    pivots={}
    for row in rows:
        vec={j:f[i] for i,j in row if f[i]}
        while vec:
            j=min(vec); a=vec[j]
            if j not in pivots:
                inv=pow(a,-1,p) if p else Fraction(1,a)
                pivots[j]={k:(inv*b%p if p else inv*b) for k,b in vec.items()}
                break
            for k,b in pivots[j].items():
                t=vec.get(k,0)-a*b
                if p: t%=p
                if t: vec[k]=t
                else: vec.pop(k,None)
    return cols-len(pivots)

def check(f,p,u,v,D):
    x=degree_formula(f,p,u,v,D); y=word_dimension(f,p,u,v,D)
    assert x==y,(f,p,u,v,D,x,y)
    return y
count=0
for p in [2,3,5]:
    forms=0
    for f in product(range(p),repeat=4):
        a,b,c,d=f
        if (a*d-b*c)%p == 0 or next(k for k in f if k)!=1: continue
        forms+=1
        for u,v in product([2,3,4],repeat=2):
            for D in range(8):
                check(f,p,u,v,D)
                count+=1
    print(p,forms,count,flush=True)
for p in [0,2,3,5]:
    vals=tuple(t%p if p else t for t in (-1,1,-1,0))
    print('Jordan',p,[check(vals,p,3,3,D) for D in range(9)])
