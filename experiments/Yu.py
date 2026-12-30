from itertools import product
E = ((0,1),(1,2),(0,2),(6,7),(7,8),(6,8),(0,3),(1,4),(2,5),(3,4),(3,5),(4,6),(5,7))
def K(p,q):
    return [[p if i==j else q*int((min(i,j),max(i,j)) in E) for j in range(9)] for i in range(9)]

def det(A):
    if not A:return 1
    if not A[0][0]:
        for i in range(1,len(A)):
            if A[i][0]:return -det([A[i]]+A[1:i]+[A[0]]+A[i+1:])
        return 0
    x=A[0][0]
    B=[[x*y-r[0]*z for y,z in zip(r[1:],A[0][1:])] for r in A[1:]]
    return det(B)//(x**(len(A)-2)) if len(A)>1 else x

def minors(A):
    return [det([r[:i] for r in A[:i]]) for i in range(1,10)]
A=K(12,5)
A[8][8]-=5
D=minors(A)
print(D)
assert min(D)>0
assert minors(K(2,1))[5]==-5
B=K(29,12)
def val(a):
    c=a[:4]+(1,)+a[4:]
    return -det([[B[i][j]-12*c[i]*c[j] for j in range(9)] for i in range(9)])
m=min(map(val,product((0,1),repeat=8)))
print(m)
assert m==3457632715

