from bands import *
from decimal import Decimal as D, getcontext
getcontext().prec=90
def hint(x):
 a=int((D(x)/S)**(D(1)/32)*S)
 while (a+1)**32<=x*S**31:a+=1
 while a**32>x*S**31:a-=1
 return a
def lo(a):return 64*S*(a-S)*(3*(a+S)**2+(a-S)**2)//(3*(a+S)**3)
def hi(a):return 32*(12*a*S*(a-S)+(a-S)**3)//(6*a*(a+S))+1
def data(l,r):
 a,u,h,d=calc(l,r)
 l,r=round(l*S),round(r*S)
 U=math.floor(u*S)-1;H=math.ceil(h*S)+1;dd=round(d*S)
 s=hint(S+l); t=hint((S*S+dd-1)//dd)
 x=D(l)/S; w=1/(1+x); R=x*x*w; k=D(lo(s))/S
 g=max(k-D('.578')+w*w/2+w**3/6-w**5/10-(x-k)/(1+R),D(3)/16*(2*R*R/(2+R*R)))
 a=int(((D('2.88')*g-2*D(hi(t+1))/S+1-(D(dd)/S)**2)*S**2/H))-1
 return (a,U,H,dd),(l,r,s,t)
def verify(p,q):
 a,u,h,d=p;b,v,k,e=q
 U=u*v;H=(h+k)*S;A=(a+b)*U**2;J=2*d*e*S;M=min(U,h*S,k*S);B=776160000000*U*S**2;T=A+J*H-B
 return J>0 and A*H>=0 and (T<=0 or T*T<=4*J*A*H or 2*J*M<=T and 0<=A*H-T*M+J*M*M)
bds,param=zip(*(data(*i) for i in gen()))
assert all(verify(b,c) for b in bds for c in bds)
def shape(z):return '⟨'+','.join(map(str,z))+'⟩'
root='LiebMasterReductionLean/'
def start(m):
 return f'''module
public import LiebMasterReductionLean.{m}

@[expose] public section
namespace Lieb.Reduction.Fourth
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
'''

open(root+'FourthCover.lean','w').write(r'''module
public import LiebMasterReductionLean.FourthMesh
public import LiebMasterReductionLean.FourthCell

@[expose] public section
open Real Lieb.Balance Lieb.Fixed
namespace Lieb.Reduction.Fourth

def valid : List Band → List Cell → ℤ → Bool
  | [], [], i => decide (32000000000000 ≤ i)
  | b::bs, c::cs, i => decide (c.l ≤ i) && decide (check b c) && valid bs cs c.r
  | _, _, _ => false

theorem valid_sound {bs : List Band} {cs : List Cell} {i : ℤ} (hv : valid bs cs i = true)
    {x : ℝ} (hx : val i ≤ x) (hy : x < 32) : ∃ b ∈ bs, Fits b x := by
  induction bs generalizing cs i with
  | nil =>
    cases cs with
    | nil =>
      simp only [valid,decide_eq_true_eq] at hv
      have he := (val_le.mpr hv).trans hx
      norm_num [val,unit] at he
      linarith
    | cons => simp [valid] at hv
  | cons b bs ih =>
    cases cs with
    | nil => simp [valid] at hv
    | cons c cs =>
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
      rcases le_total x (val c.r) with h|h
      · exact ⟨b,List.mem_cons_self,fit hv.1.2 ((val_le.mpr hv.1.1).trans hx) h⟩
      obtain ⟨a,ha,hf⟩ := ih hv.2 h
      exact ⟨a,List.mem_cons_of_mem _ ha,hf⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
def cells : List Cell := [
  INSERT]

theorem covered {x : ℝ} (hx : 0.16 ≤ x) (hy : x < 32) : ∃ b ∈ mesh, Fits b x := by
  have h : valid mesh cells 160000000000 = true := by decide +kernel
  exact valid_sound h (by norm_num [val,unit]; linarith only [hx]) hy

end Lieb.Reduction.Fourth'''.replace('INSERT',',\n  '.join(map(shape,param))))
