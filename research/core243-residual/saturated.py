from functools import lru_cache
from collections import Counter
import json
@lru_cache(maxsize=1000000)
def comp(p):
    return p<2 or any(p>d and p%d==0 for d in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)) or any(p>b and pow(b,p-1,p)!=1 for b in (2,3,5))
def scan(X,Y,N,cap=3,m=9):
    c=Counter(); M=2**m
    def visit(X,Y,N,S,Pi,O,j):
        while True:
            c['windows']+=1
            if 244*S>=486*Pi:c['over']+=1;return
            k=len(O)+j
            if N>=5 and (M+1)*244*S*(N+1)**(k+1)<M*486*Pi*(N-1)**k*(N-3):
                c['under']+=1;return
            if N>2**80:return (X,Y,N,j)
            ds=[3**i for i in range(j+1) if 3**i<=N]
            for p in O: ds += [d*p for d in ds if d*p<=N]
            candidates=sorted(set(d*2**(N//d).bit_length()-1 for d in ds))
            for p in candidates:
                if p+1>=2*N or p in X or p in Y or comp(p):continue
                f=0;u=p+1
                while u%3==0:u//=3;f+=1
                if f>j:continue
                O1=tuple(q for q in O if (p+1)%q)
                if p!=61 and all((x+1)%p for x in X):O1+=(p,)
                c['branches']+=1
                r=visit((p,)+X,frozenset(),p+1,(p+1)*S,p*Pi,O1,j-f)
                if r:return r
                Y=Y|{p}
            N=2*N-1
    import math
    S=math.prod(p+1 for p in X);Pi=math.prod(X)
    v=0;t=S
    while t%3==0:t//=3;v+=1
    O=tuple(p for p in X if p!=61 and all((q+1)%p for q in X))
    r=visit(tuple(X),frozenset(Y),N,S,Pi,O,cap-v)
    return dict(counts=c,result=str(r),seed=X,cap=cap,m=m)
if __name__=='__main__':
 for m in [9,13,23,64,262]:
    print(json.dumps(scan([367,23,31,61],[3,5503],3,m=m)),flush=True)
