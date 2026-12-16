import math
S=10**12
def calc(l,t):
 r=l*l/(1+l);w=1/(1+l)
 u=l/(1+r)
 y=t*t/(1+t)
 h=y*(t/(1+y))**2
 g=max(math.log(1+l)-.578+w*w/2+w**3/6-w**5/10-(l-math.log(1+l))/(1+r),3/16*(2*r*r/(2+r*r)))
 d=1/math.sqrt(1+.65*r*r)
 a=(2.88*g+2*math.log(d)+1-d*d)/h
 return a,u,h,d
def test(b,c):
 a,u,h,d=b
 v,t,l,s=c
 A=(a+v)*(u*t)**2;B=.77616*(u*t);D=2*d*s;H=h+l;M=min(h,l,u*t)
 w=min(M,max(0,(A+D*H-B)/(2*D)))
 return (A-D*w)*(H-w)+B*w>1e-9*H*A
def gen():
 l=[(.16,.4),(.4,.6),(.6,.9),(.9,1.2),(1.2,1.6),(1.6,2),(2,3),(3,4),(4,6),(6,10),(10,16),(16,32)]
 for k in range(24):
  d=list(map(lambda b:calc(*b),l)); bad=set()
  for i,b in enumerate(d):
   for j in range(i,len(d)):
    if not test(b,d[j]):
     bad.add(max([i,j],key=lambda p:l[p][1]/l[p][0]))
  print(k,len(l),len(bad),l[min(bad)] if bad else '')
  if not bad:return l
  l=[y for i,(a,b) in enumerate(l) for y in ([(a,(a+b)/2),((a+b)/2,b)] if i in bad else [(a,b)])]
if __name__=='__main__':gen()
