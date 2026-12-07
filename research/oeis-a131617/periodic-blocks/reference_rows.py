"""Independent exact implementation using a full modular product for each leading digit."""
import sys
lo,hi=map(int,sys.argv[1:])
M=10**340
powers=[]
f=3
for j in range(340):
    powers.append([pow(f,a,M) for a in range(1,10)])
    f=pow(f,10,M)
y=pow(3,lo,M);visits=0;maxp=0
for r in range(lo,hi+1):
    p=str(y)[::-1].find('5')
    if p<0:raise ArithmeticError(('base',r))
    maxp=max(maxp,p)
    for j in range(len(str(r)),p):
        for a,f in enumerate(powers[j],1):
            visits+=1
            if '5' not in str(y*f%M):raise ArithmeticError((r,a,j))
    y=3*y%M
print('PASS all full modular products',lo,hi,visits,'maximum base position',maxp)
