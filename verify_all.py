#!/usr/bin/env python3
"""Standalone exact-rational verifier for the finite inequalities and computations
cited in "Reducing Lieb's permanental dominance conjecture to signed block permanents
of orders two, three and four" (Python 3.9+, standard library only).

Certifies the specified scalar inequalities, polynomial bounds, outward-rounded
interval and box covers, coset word budgets, binary codes, partition frames (including
the corrected Pieri recursion and 14 large-frame curves in degrees 13-19), and finite
examples. General Hilbert-space estimates, all-degree inductions, and cited companion
results are proved analytically in the manuscript and references.
"""
import ast
from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product, product as iter_product
from math import comb, factorial, isqrt, prod
from pathlib import Path


def require(ok, *msg):
    if not ok:
        raise RuntimeError(*msg)


def syntax_audit(source=None):
    if source is None:
        source = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(source)
    forbidden = {
        "float", "complex", "eval", "exec", "compile", "__import__", "getattr",
        "pow", "round", "log", "exp", "sqrt", "Decimal", "from_float",
        "limit_denominator", "system", "popen", "Popen", "run", "input",
    }
    allowed_imports = {
        "ast", "bisect", "fractions", "functools", "itertools", "math", "pathlib",
    }
    counts = [0, 0, 0, 0]
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            require(all(a.name in allowed_imports and a.asname is None
                        for a in node.names), "import")
        if isinstance(node, ast.ImportFrom):
            require(node.module in allowed_imports and node.level == 0 and
                    all(a.name not in forbidden for a in node.names), "from")
        counts[0] += isinstance(node, ast.Assert)
        counts[1] += isinstance(node, ast.Div)
        counts[2] += (isinstance(node, ast.Constant) and
                      isinstance(node.value, (float, complex)))
        if isinstance(node, ast.Call):
            f = node.func
            if (isinstance(f, ast.Name) and f.id in forbidden) or (
                isinstance(f, ast.Attribute) and f.attr in forbidden
            ):
                counts[3] += 1
    require(counts == [0, 0, 0, 0], ("AST", tuple(counts)))
    return tuple(counts)


def expect_error(reason, action, *args):
    try:
        action(*args)
    except RuntimeError as err:
        label = err.args[0] if err.args else None
        if isinstance(label, tuple):
            label = label[0]
        require(label == reason, "unexpected rejection", reason, err.args)
        return
    raise RuntimeError("negative control did not reject", reason)


def verify_master_assembly():
    need = require
    U = 10**18
    ERR = 10000


    def ceiling(a, b):
        return -((-a) // b)


    def series(y):
        v = y * y // U
        s = 0
        for j in range(41, 0, -2):
            s = U // j + s * v // U
        return 2 * y * s // U


    L2 = series(U // 3)


    def ln(a, b=U):
        need(a > 0 and b > 0, 'log domain')
        k = a.bit_length() - b.bit_length()
        if k >= 0:
            b <<= k
        else:
            a <<= -k
        if a < b:
            a *= 2
            k -= 1
        need(-64 <= k <= 64, 'reduction')
        return k * L2 + series((a-b)*U//(a+b))


    def down(a, b=U):
        return ln(a, b)-ERR


    def up(a, b=U):
        return ln(a, b)+ERR


    def exp_lo(x):
        need(-10*U <= x <= 40*U, "exponential domain")
        if x < 0:
            return U*U // exp_hi(-x)
        v = U
        for i in range(30, 0, -1):
            v = U + x*v//(32*U*i)
        for _ in range(5):
            v = v*v//U
        return v


    def exp_hi(x):
        need(0 <= x <= 40*U, 'upper exponential')
        v = 2*U
        for i in range(30, 0, -1):
            v = U + ceiling(x*v, 32*U*i)
        for _ in range(5):
            v = ceiling(v*v, U)
        return v


    GAM = 577216*10**12


    def radial(x):
        # lower g at r=x^2/(1+x)
        beta = ceiling(U**3, x*(U+x))
        need(0 < beta <= 8*U, 'beta')
        acc = down(x)-GAM
        lo = hi = U
        for j in range(1, 50+1):
            lo = lo*beta//(U*j)
            hi = ceiling(hi*beta, U*j)
            if j % 2:
                acc += lo*(j*x+U)//(U*j)
            else:
                acc -= ceiling(hi*(j*x+U), U*j)
        d = x-down(U+x)
        r = x*x//(U+x)
        # beta was rounded up, the series is increasing in beta
        # with derivative x*exp(-beta)+(1-exp(-beta))/beta <= x+1.
        return 2*(acc-ceiling(d*U, U+r)-ceiling(x,U)-2)


    def r_floor(x):
        return x*x//(U+x)


    def table():
        need(sum(ceiling(U, j) for j in range(1, 1025))-down(2049, 2) < GAM, 'Euler')
        x = U//8
        cells = []
        while x < 40*U:
            y = min(40*U, x+x//2400)
            a, b = r_floor(x), r_floor(y)+1
            g = radial(x)
            need(g > 0, 'g')
            cells.append((a, b, g, up(b)))
            x = y
        return cells

    N = 4096
    LAMS = (100, 88)


    def dual_grid(cells):
        need(2*(down(40,1)-U-GAM) > up(40,1)+U//2, 'tail')
        for a,b,g,lg in cells:
            if a < U//3:
                need(2*g >= up(U*U+b*b,U*U), 'cold')
            if b >= U//3:
                need(2*g >= up(16,15), 'small p')
        vals = []
        for lam in LAMS:
            # Upper envelope of integer affine functions of the numerator of p.
            hull = []
            for _, _, g, lg in cells:
                m, c = lam*lg, -100*N*g
                while hull:
                    start = ceiling(hull[-1][1]-c, m-hull[-1][0])
                    if start > hull[-1][2]:
                        break
                    hull.pop()
                hull.append((m,c,start if hull else -10**60))
            idx = 0
            points = [0]*(N+1)
            for j in range(N//16, N+1):
                while idx+1 < len(hull) and hull[idx+1][2] <= j:
                    idx += 1
                m,c,_ = hull[idx]
                v = j*m+c
                # For r <= 1/72, lambda*p*log r - g <= lambda*p*log(1/72).
                v = max(v, lam*j*up(1,72), lam*j*up(40,1)-200*N*(down(40,1)-U-GAM))
                points[j] = ceiling(v,100)
            vals.append(points)
        ent = [0]+[-j*down(j,N) for j in range(1,N+1)]
        psi = [0]+[((N-j)*down(max(1,N-j),N)-(2*N-j)*up(2*N-j,2*N))//(3*j) for j in range(1,N+1)]
        ranges = []
        for i in range(N//16,N):
            h = ceiling(max(ent[i]+ent[N-i],ent[i+1]+ent[N-i-1]),2)
            top = [max(ceiling(h+v[i],i),ceiling(h+v[i+1],i+1)) for v in vals]
            need(top[0] < (L2-ERR)//3+psi[i]//2, 'small shares')
            if i == N//16:
                need(top[0]<0, 'tiny p')
            ranges.append(tuple(top))
        return [(0,0)]*(N//16)+ranges,psi


    @lru_cache(maxsize=16384)
    def ilog(j):
        return ln(j, N) if j else 0


    @lru_cache(maxsize=8192)
    def charge(s):
        # offset and slope of the entropy deduction as a function of psi
        if 2*s <= N:
            return (L2-ERR)//3,U//2
        l = N-s
        base = (-l*ilog(l)-s*ilog(s)-N*ERR-l*(L2+ERR))//(3*s)
        return base, (2*l*U//N-ceiling(l*U,2*s))


    def divplus(x,y,a,b):
        if x <= 0 or x*b <= y*a:
            return 0
        need(a>0, 'zero prediction')
        return max(0, x*(ilog(x)+ilog(a+b)-ilog(a)-ilog(x+y)-4*ERR)
                   +y*(ilog(y)+ilog(a+b)-ilog(b)-ilog(x+y)-4*ERR))


    def check_edges(grids):
        values,ps = grids
        penalty = ceiling(2*(88*up(88,100)+12*U),100)

        @lru_cache(maxsize=16384)
        def prices(l,r):
            a = values[l:r]
            return max(t[0] for t in a),max(t[1] for t in a)

        def row(i,j,h,k):
            a,b = prices(i,j)
            share = min(N, ceiling(k*N,i))
            c,d = charge(share)
            price = c+ps[i]*d//U
            return a-price,b-price+ceiling(12*up(j,h),100)

        def savings(i,j,u,v,h,k,z,t):
            # p in [i,j], q in [u,v], arrow in [h,k], return in [z,t].
            y = divplus(z, k-z, k, max(0,u-k))
            if 2*h <= j:
                return y
            r = max(z, N-j-v+2*h-t, (N-j-v+2*h)//2)
            x = max(0,h-t)
            B = max(0,min(N-i-r, v-h-x))
            A = max(0,min(N-u-r, j-h-x))
            return (y+divplus(x,B,k,N-j)+divplus(r,A,N-i,max(0,i-k))
                    +divplus(x,B,j-h,N-j))

        stack = [(N//16,N,N//16,N,N//32,N//2,0,N//3+1)]
        counts = [0]*4
        while stack:
            i,j,u,v,h,k,z,t = stack.pop()
            j = min(j,v)
            u = max(i,u)
            k = min(k,j,ceiling(j+N-u,2),ceiling(3*j+N,6),
                    ceiling(3*(j+v)-N,6) if h*6>=N else ceiling(j+v,4) if k*6<=N else ceiling(j+v,2))
            i = max(i,h)
            t = min(t,k,N-u)
            z = max(z,2*h-j)
            if j<i or v<u or k<h or t<z or 2*k<=i or (h*6<N and (j+v)*3<2*N and 4*h>j+v):
                counts[0]+=1
                continue
            if i==N or u==N:
                counts[0]+=1
                continue
            a,b = row(i,max(j,i+1),h,k)
            c,d = row(u,max(v,u+1),h,k)
            debt = min(a+c,b+d+penalty)
            if debt<=0:
                counts[1]+=1
                continue
            if 6*k*debt <= (savings(i,j,u,v,h,k,z,t)+savings(u,v,i,j,h,k,z,t)):
                counts[2]+=1
                continue
            widths = (j-i,v-u,k-h,(t-z)//3)
            m = max(widths)
            if m<=1 and max(j-i,v-u,k-h,t-z)>1:
                widths = (j-i,v-u,k-h,t-z)
                m = max(widths)
            need(m>1, ('edge',i,j,u,v,h,k,z,t,debt))
            l = widths.index(m)*2
            parts = [i,j,u,v,h,k,z,t]
            mid = (parts[l]+parts[l+1])//2
            for s in (0,1):
                child = parts.copy()
                child[l+s] = mid
                stack.append(child)
            counts[3]+=1
        return counts


    @lru_cache(maxsize=32768)
    def power(x, n, d, upper=True):
        if x == 0:
            return 0
        y = ln(x)
        if upper:
            z = ceiling(n*y+abs(n)*ERR, d)
            return exp_hi(z) if z>=0 else ceiling(U*U,exp_lo(-z))
        return exp_lo((n*y-abs(n)*ERR)//d)


    def radial_rows(cells, a):
        # alpha=4/5 or 3/5, lambda=a*alpha=12/5
        def value(g):
            return exp_lo(12*g//5)
        need(24*(down(40,1)-U-GAM)>5*up(4*40**2,1), 'far')
        # crude quadratic envelope
        for _, y, g, _ in cells:
            need((value(g)-U)*100*U>=82*y*y,'coercivity')
        alpha = 4 if a==3 else 3
        factor = power((a+1)*U,-74*(5-alpha),500)
        if a==4:
            factor=ceiling(factor*power(33*U//32,1,5),U)
        cap = factorial(a)*U
        need(factor*power(101*U//100,2*alpha*a-20,5*a) < 82*U*U//100,'small spread')
        need(100*factor*power(cap,2*alpha*a-20,5*a) < 150*U*U,'large spread')
        need(factor*power(110*U//100,2*alpha*a-20,5*a)<U*U,'near origin')
        # Group twenty consecutive intervals, retaining the lower left gain.
        rows=[]
        for j in range(0,len(cells),20):
            first = cells[j]
            end = cells[min(j+19,len(cells)-1)]
            rows.append((first[0],end[1],value(first[2])))
        tilts=[(k,ceiling(U*U,exp_lo(k*U//10))) for k in range(1,101)]

        def test(p,q,b,m):
            m=min(q,m)
            if m*m>100*U*U and b<U//4:
                return False
            M=ceiling(m*m, power(p,10-2*alpha,5,False))
            B=ceiling(factor*power(q,2*alpha*a-20,5*a),U)
            f=min(U,ceiling(m*U,p))
            if M <= U and B <= 82*U//100:
                return True
            if b<=U//72 and (M>U or B>U):
                return False
            # fixed tilts cached inside box, powers exp(l f)
            cache={}
            for _,r,F in rows:
                if r < b:
                    continue
                D=ceiling(B*(r-b)**2,U*U)
                if M+D<=F:
                    continue
                if f==U or (U-f)*M<=D*f:
                    return False
                k=100 if not D else min(100,max(1,(10*ln((U-f)*M,D*f)+U//2)//U))
                if k not in cache:
                    cache[k]=exp_hi(ceiling(k*f,10))
                if (M*tilts[k-1][1]+D*U)*cache[k]>F*U*U:
                    return False
            return True

        count=0
        stack=[(U//256,a*(a-1)*U//2,U,cap)]
        while stack:
            s,t,p,q=stack.pop()
            count+=1
            if a==3:
                T=2*isqrt(ceiling(t**3,27*U))+2
                p=max(p,2*s,U+s-T)
                q=min(q,U+t+T)
                if q<p:
                    continue
                v=p-U-t
                w=q-U-s
                h=max(0,v,-w)
                m0=max(U+w,U-v//2+isqrt(3*max(0,T*T-h*h))//2+1)
                b=power(U+s,2,3,False)-U
                m=min(ceiling(power(m0,4,5)*power(q,1,5),U),power(ceiling(m0**5+t**5,U**4),1,5))
            else:
                p=max(p,U+s//3)
                q=min(q,ceiling((2*U+t)**2,4*U)+isqrt(ceiling(8*t**3,27*U))+1)
                if q<p:
                    continue
                mu=U+s//2
                V=min(U,ceiling(U*U,s),ceiling((6*U-s)*U*U,s*s))
                b=max(isqrt((U+s)*U),mu*exp_lo(-ceiling(V*(up(mu)-U+(U*U+mu-1)//mu),U))//U)-U
                d=min(4*U,U+ceiling(t*t,4*U),U+ceiling(t,2),ceiling(q+U+4*(isqrt(q*U)+1),6))
                m=ceiling(power(d,4,5)*power(q,1,5),U)
                D=min(U-s//6,U-s+isqrt(ceiling(8*t**3,27*U))+1+ceiling(t*t,4*U))
                m=max(m,power(ceiling((q+D)**5+(q-D)**5,32*U**4),1,5))
            if test(p,q,b,m):
                continue
            need(max(t-s,q-p)>10**10,('row',a,s,t,p,q,b,m))
            if t-s>=q-p:
                mid=(s+t)//2
                stack.extend(((s,mid,p,q),(mid,t,p,q)))
            else:
                mid=(p+q)//2
                stack.extend(((s,t,p,mid),(s,t,mid,q)))
        return count


    def combined(cells):
        # Four permanents. Budgets for the two off-diagonal 22 blocks.
        B0=power(5*U,-8,25)
        def cost(q,x,y,z):
            if q==4:
                return 5*x*x+5*y*y+6*z*z
            return x*x*(1+isqrt(x))+y*y*(1+isqrt(y))+2*z*z*(1+isqrt(z))
        def fits(q,x,y,z,F):
            return cost(q,x,y,z)<=(5*F*F if q==4 else F*F*isqrt(F))

        heights=[U]+[exp_lo(g*12//5) for _,_,g,_ in cells]
        ends=[U//72+1]+[y for _,y,_,_ in cells]
        tilts=[(ceiling(U*U,exp_lo(k*U//10)),ceiling(U*U,exp_lo(k*3*U//50)),
                ceiling(U*U,exp_lo(k*2*U//25))) for k in range(81)]
        from bisect import bisect_left
        def test(s,t,p,h,b,d,tiny=False):
            f=min(U,ceiling((p+d)*U,2*p))
            a=power(h,6,5)
            l=power(h,1,5)
            X=ceiling(a*f*f,U*U)
            o=min(U//2,ceiling((6*U+t)*t,6*p))
            Y=ceiling(a*o*o,U*U)
            Z=min(Y,l)
            B=ceiling(B0*l*power(f,61,125),U*U)
            J=ceiling(B0*power(p,-11,250),U)
            if tiny:
                X=U
                need(max(Y,Z)<=U//50000 and max(B,J)<61*U//100,'small core')
            # large radius
            if not (max(B,J)<12*U//10 and max(X,Y,Z)<50*U):
                return False
            # if diagonal fits at 1 and movement at .82 r^2
            def both(q,A,C,D,H,K,F):
                return (fits(q,A+H,C+ceiling(H,2),D+ceiling(K,2),F) and
                        fits(q,A+ceiling(H,2),C+H,D+K,F))
            easy=all(both(q,X,Y,Z,0,0,U) and both(q,0,0,0,B,J,82*U//100) for q in (4,5))
            if easy:
                return True
            cache={}
            def good(j,k):
                F=heights[j]
                r=ends[k]
                if r<b:
                    return True
                H=ceiling(B*(r-b)**2,U*U)
                K=ceiling(J*(r-b)**2,U*U)
                for q in (4,5):
                    if both(q,X,Y,Z,H,K,F):
                        continue
                    if f==U or k-j>15:
                        return False
                    def tilted(n):
                        if n not in cache:
                            e,zz,ww=tilts[n]
                            cache[n]=(ceiling(X*e,U),ceiling(Y*e,U),ceiling(Z*zz,U),
                                      ceiling(Z*ww,U),exp_hi(ceiling(n*f,10)))
                        x,y,z,w,den=cache[n]
                        return both(q,x,y,w if q==4 else z,H,K,F*U//den)
                    hi=80
                    lo=0
                    while hi-lo>1:
                        mid=(hi+lo)//2
                        if tilted(mid):
                            break
                        # search only, both() must certify any accepted tilt
                        if X*tilts[mid][0]*(U-f)>H*U*f:
                            lo=mid
                        else:
                            hi=mid
                    else:
                        if k>j or not any(tilted(n) for n in range(1,81)):
                            return False
                return True
            for dr in (7,12,24,4,30,18):
                j=bisect_left(ends,b+U*dr//10)
                if not good(j,j):
                    return False
            todo=[(int(tiny),len(ends)-1)]
            while todo:
                j,k=todo.pop()
                if good(j,k):
                    continue
                if j==k:
                    return False
                m=(j+k)//2
                todo.extend(((m+1,k),(j,m)))
            return True
        need(test(0,U//256,U,101*U//100,0,U,True), "small origin")
        count=0
        stack=[(U//256,6*U,U,24*U)]
        while stack:
            s,t,p,h=stack.pop()
            count+=1
            top=ceiling((2*U+t)**2,4*U)+isqrt(ceiling(8*t**3,27*U))+1
            p=max(p,U+s//3,s, U+s-isqrt(ceiling(8*t**3,27*U))-1-ceiling(t*t,4*U))
            h=min(h,top)
            if p>h:
                continue
            mu=U+s//2
            V=min(U,ceiling(U*U,s),ceiling(min(6*U-s,4*(top-p))*U*U,s*s))
            tri=isqrt(8*s**3//(27*U))
            V=min(V,ceiling((4*(top-p)+tri)*U**2,t*t+3*tri*U)*t*t//(s*s)+2)
            b=max(isqrt((U+s)*U),mu*exp_lo(-ceiling(V*(up(mu)-U+ceiling(U*U,mu)),U))//U)-U
            y=isqrt(s*U//6)
            d=ceiling((U+3*y)*(U-y)**3,U**3)
            if test(s,t,p,h,b,d):
                continue
            need(max(t-s,h-p)>10**10,('combo',s,t,p,h,b,d))
            if t-s>=h-p:
                mid=(s+t)//2
                stack.extend(((s,mid,p,h),(mid,t,p,h)))
            else:
                mid=(p+h)//2
                stack.extend(((s,t,p,mid),(s,t,mid,h)))
        return count


    def mul(seq):
        result = 1
        for x in seq:
            result *= x
        return result


    def parts(n, k=None):
        if n == 0:
            yield ()
            return
        for i in range(min(n,k or n),0,-1):
            for a in parts(n-i,i):
                yield (i,)+a


    def transpose(a):
        return tuple(sum(x>i for x in a) for i in range(a[0]))


    def dim(a):
        b=transpose(a)
        return factorial(sum(a))//mul(x-j+b[j]-i-1 for i,x in enumerate(a) for j in range(x))


    @lru_cache(None)
    def pier(a):
        if not a:
            return Q(1)
        vals=[]
        for vert,b in enumerate((a,transpose(a))):
            for mu in product(*(range(y,x+1) for x,y in zip(b,b[1:]+(0,)))):
                k=sum(b)-sum(mu)
                if k:
                    child=tuple(x for x in mu if x)
                    if vert and child:
                        child=transpose(child)
                    rate=Q(1,factorial(k)) if vert else Q(factorial(k),k**k)
                    vals.append(pier(child)*rate)
        return min(vals)


    @lru_cache(None)
    def pier_direct(a):
        # Independent check removing vertical strips directly by decrementing rows by 0 or 1.
        if not a:
            return Q(1)
        vals=[]
        for mu in product(*(range(y,x+1) for x,y in zip(a,a[1:]+(0,)))):
            k=sum(a)-sum(mu)
            if k:
                vals.append(pier_direct(tuple(x for x in mu if x))*Q(factorial(k),k**k))
        for mu in product(*(range(max(0,x-1),x+1) for x in a)):
            if any(mu[i]<mu[i+1] for i in range(len(mu)-1)):
                continue
            k=sum(a)-sum(mu)
            if k:
                vals.append(pier_direct(tuple(x for x in mu if x))*Q(1,factorial(k)))
        return min(vals)


    @lru_cache(None)
    def frame(a):
        b=transpose(a)
        col=Q(1)
        for h in set(b):
            m=b.count(h)
            col*=Q(factorial(m),m**m*factorial(h)**m)
        return Q(factorial(sum(a)),dim(a)**2)*min(col,pier(a))


    def large_frame_curves(targets):
        # Fixed point arithmetic. I is the unit of both ordinary and logarithmic amounts.
        I = 1 << 36
        N = 210


        def up(x,d=I):
            return -((-x)//d)


        def fixed(q):
            return up(q.numerator*I, q.denominator)


        def rootup(x):
            return isqrt(x*I-1)+1 if x else 0


        @lru_cache(None)
        def lograw(a,b):
            need(b <= a <= 2*b, "log mantissa")
            t = ((a-b)*I)//(a+b)
            z = t*t//I
            s = 0
            for k in range(1,32,2):
                s += t//k
                t = t*z//I
            return 2*s


        TWO = lograw(2,1)


        @lru_cache(32768)
        def ln(a,b=I):
            need(min(a,b)>0,"log argument")
            k = a.bit_length()-b.bit_length()
            a <<= max(0,-k)
            b <<= max(0,k)
            if a<b:
                a <<= 1
                k -= 1
            return k*TWO+min(0,k)*128+lograw(a,b)


        def lhi(a,b=I):
            return -ln(b,a)


        @lru_cache(32768)
        def ex(v):
            need(v<=0,"nonpositive exponent")
            u = up(I*I,I+((-v)>>18))
            for _ in range(18):
                u = up(u*u)
            return u


        @lru_cache(None)
        def sph(n,m):
            return ln(prod(range(n,n+n*m)),1)-n*m*sum(up(I,i) for i in range(1,n))


        # H_t(x)+b*x has at most one interior minimum beyond x=1.
        @lru_cache(None)
        def tangent(t,b):
            # On x >= 1/(t-1) the derivative has sign x+b*x*x-log(t*x).
            # The numerator is convex and negative at x=1/2.
            a = I//2
            c = 16*I
            def deriv(x):
                return x + (b*x*x)//(I*I) - lhi(t*x,I*I)
            need(t>=3*I and 0<=b<=4*I,"tangent parameters")
            need(I//2+up(b,4)<ln(t,2*I),"lower tangent bracket")
            need(deriv(c)>0,"upper tangent bracket")
            for _ in range(23):
                m=(a+c)//2
                if deriv(m)<0:
                    a=m
                else:
                    c=m
            # The exact root may lie a little left of a. Use a certified bracket.
            a -= I//4096
            if a+up(b*a*a,I*I)-ln(t*a,I*I)>0:
                return 0
            return min(t, ((I+c)*ln(t*a,I*I)+I*I)//c+b*a//I)


        def gain_parts(n,k,u,v):
            d=k+2
            x=u-I
            z=rootup((n-1)*(v-I))
            y=min(I,v-I)//d+1
            l=min(z,3*y+up(2*z,n+2))
            rebate=n*(d-1)**2*x*3*I//(2*d*(n+1)*(3*I+2*l))
            a=max(0,I*I//(I+z)-up(I,n))//d
            rep=n*(k+1)*a*a*48//(100*I)
            return rebate,rep


        @lru_cache(None)
        def stars(n,k):
            # Spherical coefficient for a center and k leaves, before the frame.
            m=k+1
            common=sph(n,m)+n*(m*I-(m+1)*lhi(m+1,1))
            u=I
            best=10**30
            mesh = 48 if k < 20 else 16
            points=[I+I*j//mesh for j in range(1,2*mesh+1)]+[4*I,6*I,n*I]
            for v in points:
                if v<=u:
                    continue
                lp=ln(3*I+n*(u-I),3*I)//2
                a=-10**30
                for t in ((k+2)*I, (k+1)*I+I*I//v):
                    x=min(v,5*I)
                    b=min(4*I,max(0, (ln(t*x,I*I)-x)*I*I//(x*x)))
                    # Omit uncertain support candidates.
                    for z in (b,0, I//4) if k==2 else (b,0):
                        if (I//2+(z+3)//4 >= ln(t,2*I)):
                            continue
                        cand=common+n*(k*ln(t)-t+tangent(t,z)-up(z*v))+(k-1)*lp
                        if t==(k+2)*I:
                            cand += sum(gain_parts(n,k,u,v))
                        a=max(a,cand)
                best=min(best,a)
                u=v
                if v>=n*I:
                    break
            return best


        @lru_cache(None)
        def profile(n, frame):
            lf=lhi(frame.numerator,frame.denominator)
            return [stars(n,k)-k*lf for k in range(2,N+1)]


        def hull(vals):
            poly=[]
            for j,w in enumerate(vals):
                while len(poly)>1:
                    a,b=poly[-2]
                    c,d=poly[-1]
                    if (d-b)*(j-c)>=(w-d)*(c-a):
                        break
                    poly.pop()
                poly.append((j,w))
            return [(j-i,ex(up(v-u,j-i))) for (i,u),(j,v) in zip(poly,poly[1:])]


        def pack(x,z):
            k,r=divmod(x,z)
            return [(k,z),(1,r)]


        def energy(v):
            return up(sum(k*x*x for k,x in v))


        def spin(v):
            s=sum(k*x for k,x in v)
            return up(sum(k*x*(x+isqrt(x*x+(s-x)**2)+1) for k,x in v),2*I)


        def price(x,h,z,e):
            if x<=0:
                return I
            v=pack(x,z)
            e=min(e,energy(v))
            p=min(up(x*x+I*e,2*I),spin(v))
            if h<I:
                d=I-h+z
                p=min(p,up(x*z,d),e+up(max(0,x*x-I*e)*z,I*d),
                      up(I*h*e,h*(I-h)+I*e))
            return I+p


        def cap(h,z,e,k,j):
            d=price(h,h,z,e)
            a,b=0,z
            while b-a>4096:
                t=(a+b)//2
                v=max(I*I+k*t*t//I,j*t*t//I)
                if t*t>=e*I or v>=d*price(h-t,h,z,e-(t*t//I)):
                    b=t
                else:
                    a=t
            return b


        @lru_cache(8192)
        def series(h):
            p=I
            total=0
            for k in range(2,30):
                total+=up(2*p,k)
                p=up(h*p)
            return total+up(2*p*I,30*(I-h))


        def locality(k,h,e,getk,pieces,steps):
            # Endpoint energies normalized by e, monotone integrands in s.
            d=up(2*k*e)
            for l in range(pieces):
                y=up((l+1)*d,pieces)
                a=e*l//pieces
                a1=up(e*(l+1),pieces)
                extra=max(0,getk(rootup(a1))-k)*I*I//(I+up(2*getk(0)*e))**2
                lhs=rhs=0
                for i in range(1,steps+1):
                    base=steps*I
                    lhs+=k*base*(base+i*(3*d-y))//((base+i*(d+y))*(base+2*i*d))
                    rhs+=up(2*i*I*I*steps,
                            steps*(base-i*h+i*a*I//h)+i*i*a)
                if lhs+steps*extra < rhs:
                    return False
            return True


        def below_exp(t):
            if t<=-18*I:  # Zero is a safe lower bound for the exponential.
                return 0
            u=I+(t>>18)
            for _ in range(18):
                u=(u*u)//I
            return u


        def sparse(h,z,e,n,q):
            if h>=I or e==0:
                return False
            def getk(z):
                y=up(z*I,isqrt(q*I))
                if (n*n+1)*y<=n*I:
                    a=(n*n+1)*I//(2*n)
                else:
                    a=(2*(n*n+1)*y-n*I)*I*I//(2*(n*n+1)*y*y)
                return a*(4*n-5)*I//(4*n*q)
            k=getk(z)
            if ln(I*I+4*k*e,I*I)*I >= 4*e*series(h):
                return True
            if h*10>9*I:
                return False
            if locality(k,h,e,getk,24,128):
                return True
            return n==6 and h*100<71*I and locality(k,h,e,getk,80,384)


        def cell(par,lo,h):
            n,f,damp,joint=par
            q=fixed(damp)
            j=joint.numerator*I//joint.denominator
            k=n*I*I//q
            z=min(h,rootup(q))
            e=up(h*z)
            for _ in range(9):
                e=min(e,energy(pack(h,z)))
                last=z
                z=cap(h,z,e,k,j)
                if z==last:
                    break
            tab=profile(n,f)
            for _ in range(4):
                e=min(e,energy(pack(h,z)))
                if sparse(h,z,e,n,q):
                    return True
                if lo<=0:
                    return False
                tariff=price(h,h,z,e)
                lp=lhi(tariff)
                vals=[0,lhi(z)]
                for m,a in enumerate(tab,2):
                    x=up(m*vals[-1],m-1)
                    x=min(x,up((m+1)*lp-a,2),up(m*lhi(e,m*I),2))
                    # Geometric-mean lower trials for the mass already removed.
                    if m<=9:
                        u=x
                        lower=x-lp-1
                        for __ in range(6):
                            g=(lower+u)//2
                            w=below_exp(g//m)
                            t=m*lp+lhi(price(h-m*w,h,z,e))
                            if up(t-a,2)<=g:
                                u=g
                            else:
                                lower=g
                        x=u
                    vals.append(x)
                v=hull(vals)
                tail2=up(tariff*f.numerator*97**n,f.denominator*(20*N)**n)
                tail=up(2*N*rootup(tail2),n-2)
                if sum(nv*t for nv,t in v)+tail<lo:
                    return True
                e1=min(e,energy(v)+up(N*tail2,n-1))
                z1=cap(h,z,e1,k,j)
                if (z,e)==(z1,e1):
                    break
                e,z=e1,z1
            return False


        def cover(par):
            n,f,q,j=par
            need(n>=4 and f>0 and 0<q<=1 and j>0,("parameters",par))
            top=32*n
            need((20*top*(n-2))**n>f*(1+top*top)*(97*n)**n,"large radius")
            def split(l,h):
                if cell(par,l,h):
                    return 1
                need(h-l>I//32768,("radius",par,Q(l,I),Q(h,I)))
                m=(l+h)//2
                return split(l,m)+split(m,h)
            leaves=split(0,top*I)
            return leaves
        def bridge_checks():
            # Appendix E. The entries stand for coefficients of
            # tr(C_i C_j), tr(D_i C_j), tr(D_j C_i), omitting (1-ell).
            initial=(2,0,0)
            upgrades=((-2,2,0),(-2,0,2))
            mean=tuple(initial[i]+Q(sum(a[i] for a in upgrades),2)
                       for i in range(3))
            need(mean==(0,1,1), "mean matching activity")
            # Finite orientation regressions. Independence for arbitrary
            # matchings is the uniform-order argument in the text.
            for r in range(1,4):
                counts=[0]*(1<<r)
                for order in permutations(range(2*r)):
                    mask=sum(1<<i for i in range(r)
                             if order.index(2*i)<order.index(2*i+1))
                    counts[mask]+=1
                need(all(c*(1<<r)==factorial(2*r) for c in counts),
                     "disjoint orientations",r)
            need(4*(Q(1,2)-Q(1,3))==Q(2,3), "one-root integral")
            need(price(0,0,0,0)==I and below_exp(-18*I)==0,
                 "empty row and exponential cutoff")
            for n in range(13,20):
                # Compare monomials after clearing the rising factorial.
                # Each coefficient from the simplex rule is r! by the
                # multinomial formula. Expand the power sums separately.
                for r,terms in ((2,((1,(1,1)),(1,(2,)))),
                                (3,((1,(1,1,1)),(3,(1,2)),(2,(3,))))):
                    coeff={}
                    for weight,powers in terms:
                        for idx in product(range(n),repeat=len(powers)):
                            key=tuple(sorted(i for i,k in zip(idx,powers)
                                             for _ in range(k)))
                            coeff[key]=coeff.get(key,0)+weight
                    need(len(coeff)==comb(n+r-1,r) and
                         all(c==factorial(r) for c in coeff.values()),
                         "simplex moment numerator",n,r)
                for k in range(2,N+1):
                    need(gain_parts(n,k,I,I)[0]==0 and
                         gain_parts(n,k,n*I,n*I)[1]==0,
                         "orthonormal and collinear endpoints",n,k)
            # S=dI, L=n. The sphere tail is (1-z/n)^(n-1) up to z=n.
            # The positive eigenvalue disappears at and above that point.
            for n in range(13,20):
                for d in (4,N+2):
                    for z in (0,1,n-1,n,n+1):
                        s=Q(z,d*n)
                        a=1-s*d
                        tail=Q(a,a+s*d)**(n-1) if a>0 else Q(0)
                        need(tail==max(0,1-Q(z,n))**(n-1)
                             and tail<=Q(n,n+z*(n-1)), "spherical tail")
        bridge_checks()
        # Exact Bernstein check of radial gain -(a-a^2/2+a^3/3)+(1+1/(a(1+a)))(a^2-a^4/2) >= (12/25)a^2 on [0,1/4].
        poly=[Q(1,50),Q(14,75),Q(-5,6),Q(-1,2)]
        bpoly=[poly[j]*Q(1,4)**j for j in range(4)]
        bcoeff=[sum(bpoly[j]*Q(comb(k,j),comb(3,j)) for j in range(k+1)) for k in range(4)]
        need(min(bcoeff)>0,'radial gain Bernstein')
        # Euler constant check e^(1+gamma) < 97/20 via H_64 - log(129/2).
        need(I+sum(up(I,k) for k in range(1,65))-ln(129,2)<ln(97,20),'large-frame Euler')
        # Negative control: reject impossible large frame F=10^30 at n=13.
        expect_error("large radius", cover,(13,Q(10**30),Q(1),Q(37)))
        return sum(cover(par) for par in targets)


    def diagrams():
        need(frame((3,1))==Q(16,27) and frame((2,1,1))==Q(4,9),'point frame')
        need(frame((12,1))==Q(48173125,20736),'12,1 frame regression')
        need(Q(factorial(12)**2,12**2*12**12)==Q(3705625,20736)>178,'rank-two witness')
        expect_error("unit frame fails at (12,1)", need,frame((12,1))<=1,'unit frame fails at (12,1)')
        j_pair={13:37,14:47,15:60,16:76,17:96,18:120,19:152}
        counts=[]
        split=0
        max_split=Q(0)
        nonunit=0
        nonunit_by_deg=[]
        targets=[]
        for n in range(4,20):
            P=list(parts(n))
            need(sum(dim(a)**2 for a in P)==factorial(n),'table size')
            if n<=14:
                for a in P:
                    need(pier(a)==pier_direct(a),('pier direct',a))
            pairs=[a for a in P if a>transpose(a) and len(a)>1]
            if 5<=n<=12:
                counts.append(len(pairs))
            if n>=13:
                max_nonpt=Q(0)
                pt_f=None
                deg_nonunit=0
                for a in pairs:
                    fmax=max(frame(a),frame(transpose(a)))
                    if fmax>1:
                        nonunit+=1
                        deg_nonunit+=1
                        if a==(n-1,1):
                            pt_f=fmax
                        elif fmax>max_nonpt:
                            max_nonpt=fmax
                nonunit_by_deg.append(deg_nonunit)
                need(pt_f==frame((n-1,1)) and max_nonpt==frame((n-2,2)) and max_nonpt>1,('deg 13-19',n))
                j=Q(j_pair[n])
                q_pt=max(Q(n*n-4,4*(n-1)**2),Q(n,(n-1)**2))
                targets.append((n,max_nonpt,Q(1),j))
                targets.append((n,pt_f,q_pt,max(Q(n+1,q_pt),Q(j,q_pt))))
            if n>=6:
                for a in P:
                    if a==transpose(a):
                        fa=frame(a)
                        need(4*fa<=1,'split')
                        if fa>max_split:
                            max_split=fa
                        split+=1
            if n==7:
                need([a for a in P if a==transpose(a)]==[(4,1,1,1)],'seven')
                need(len(pairs)==6 and dim((4,1,1,1))==20,'A7')
        need(counts==[2,4,6,9,13,19,26,36] and sum(counts)==115,'pair count')
        need(split==44 and max_split==Q(15,64) and nonunit==141 and nonunit_by_deg==[9,13,15,18,23,29,34],('counts',split,nonunit))
        intervals=large_frame_curves(targets)
        return counts,split,nonunit,intervals


    def compose(g,h):
        return tuple(g[x] for x in h)


    def sign(g):
        return (-1)**sum(g[i]>g[j] for i,j in combinations(range(len(g)),2))


    def inv(g):
        return tuple(g.index(i) for i in range(len(g)))


    def cycles(g):
        seen=set()
        out=[]
        for i in range(len(g)):
            if i not in seen:
                j=i
                k=0
                while j not in seen:
                    seen.add(j)
                    k+=1
                    j=g[j]
                out.append(k)
        return tuple(sorted(out,reverse=True))


    def perm_val(C,g):
        return mul(C[i][j] for i,j in enumerate(g))


    def permanent(C):
        # Ryser with integer row sums
        n=len(C)
        ans=0
        sums=[0]*n
        parity=(-1)**n
        for j in range(1,1<<n):
            col=(j&-j).bit_length()-1
            inc=1 if not j&(2<<col) else -1
            parity=-parity
            for i in range(n):
                sums[i]+=inc*C[i][col]
            ans+=parity*mul(sums)
        return ans


    def pairings():
        return [((1,0,3,2)),((2,3,0,1)),((3,2,1,0))]


    def quotient(g):
        if len(g)==3:
            return g
        v=pairings()
        return tuple(v.index(compose(compose(g,d),inv(g))) for d in v)


    def coset_audit(n):
        G=list(permutations(range(n)))
        buckets={}
        for g in G:
            k=sign(g) if n==3 else quotient(g)
            buckets.setdefault(k,[]).append(g)
        charges={}
        for group in buckets.values():
            for g,h in permutations(group,2):
                words=[z for z in product(*[sorted({i,j}) for i,j in zip(g,h)]) if len(set(z))==n-1]
                need(len(words)>0,'mixing')
                for z in words:
                    charges[z]=charges.get(z,Q(0))+Q(1,len(words))
        need(max(charges.values())<=1,'frame budget')
        if n==4:
            need(len(buckets)==6 and all(len(b)==4 for b in buckets.values()),'V4')
            need(all(quotient(compose(g,h))==compose(quotient(g),quotient(h))
                     for g,h in product(G,repeat=2)),'quotient')
        return len(charges)


    def scalar(C,group,wt):
        return sum(perm_val(C,g)*wt(g) for g in group)


    def third(C,group,wt):
        vals=[0,0,0]
        for g in group:
            vals[wt(g)]+=perm_val(C,g)
        x,y,z=vals
        return x*x+y*y+z*z-x*y-x*z-y*z


    def small_tables(n):
        G=list(permutations(range(n)))
        A=[g for g in G if sign(g)>0]
        point=lambda g: sum(i==x for i,x in enumerate(g))-1
        chars=[lambda g:1,sign]
        if n>=3:
            chars.append(point)
        if n==4:
            chars.extend([lambda g:sign(g)*point(g),lambda g:point(quotient(g))])
        identity=G[0]
        for x,y in product(chars,repeat=2):
            need(sum(x(g)*y(g) for g in G)==len(G)*(x is y),'orthogonality')
        need(sum(c(identity)**2 for c in chars)==len(G),'small dimensions')
        # Two dense integer Grams, each with two packets.
        for case in (1,2):
            roots=[tuple((i*j+3*i+2*j+case)%5-2+4*(i==j) for j in range(2*n)) for i in range(2*n)]
            gram=[[sum(u*v for u,v in zip(x,y)) for y in roots] for x in roots]
            a=[r[:n] for r in gram[:n]]
            b=[r[n:] for r in gram[n:]]
            c=[r[n:] for r in gram[:n]]
            pa,pb,total=map(permanent,(a,b,gram))
            need(total>=pa*pb>0 and permanent(c)==scalar(c,G,chars[0]),'PSD')
            for group,chi in [(G,f) for f in chars]+([(A,point)] if n==4 else []):
                d=chi(identity)
                diag=scalar(a,group,chi)*scalar(b,group,chi)
                hs=sum(chi(compose(inv(g),h))*perm_val(c,g)*perm_val(c,h)
                       for g,h in product(group,repeat=2))
                need(0<=hs<=diag and diag+hs<=d*d*total,'color square')
            if n>=3:
                for g,h in product(A,repeat=2):
                    need((quotient(g)[0]+quotient(h)[0])%3==quotient(compose(g,h))[0],'rotation')
                get=lambda g:quotient(g)[0]
                weights=[third(x,A,get) for x in (a,b,c)]
                need(weights[2]<=total and weights[0]*weights[1]<=(total-weights[2])**2,'alternating line')
                need(all(isqrt(w)**2==w for w in weights[:2]),'real diagonals')
                if n==4:
                    odd=[g for g in G if sign(g)<0]
                    E=[scalar(x,A,chars[0]) for x in (a,b,c)]
                    O=[scalar(x,odd,chars[0]) for x in (a,b,c)]
                    Z=[third(x,odd,get) for x in (a,b,c)]
                    spare=total-E[0]*E[1]-E[2]**2-O[0]*O[1]-O[2]**2-2*Z[2]
                    need(spare>=0 and spare**2>=4*Z[0]*Z[1],'two quartets')
                    K=[g for g in G if quotient(g)==(0,1,2)]
                    for mask in range(4):
                        line=lambda g:(-1)**bin(mask&g[0]).count('1')
                        need(all(line(compose(g,h))==line(g)*line(h) for g,h in product(K,repeat=2)),'Klein')
                        need(scalar(a,K,line)*scalar(b,K,line)+scalar(c,K,line)**2<=total,'Klein price')
            need(permanent([[x*x for x in r] for r in gram])<=total*total,'square')


    def act(g,x):
        return sum(((x>>i)&1)<<j for i,j in enumerate(g))


    def span(gens):
        values={0}
        for x in gens:
            values.update([x^y for y in values])
        return values


    def code_audit(b):
        n=1<<b
        full=set(range(n))
        even={x for x in full if bin(x).count('1')%2==0}
        constants={0,n-1}
        generators=[]
        for i in range(2,b):
            v=list(range(b))
            v[0],v[1],v[i]=1,i,0
            generators.append(tuple(v))
        for x in full-constants:
            S=span([x])
            while True:
                new=span(S|{act(g,y) for g in generators for y in S})
                if new==S:
                    break
                S=new
            need(S>=even,'module')
        for code in ({0},constants,even,full):
            orth={x for x in full if all(bin(x&y).count('1')%2==0 for y in code)}
            for s in full:
                need(sum((-1)**bin(s&x).count('1') for x in orth)==len(orth)*(s in code),'filter')
        # Modulo constants, solve the binary crossed equations on A_b on star generators.
        # A cube forces support on its triple after subtracting a constant.
        triples=[]
        for g in generators:
            triples.append([x for x in full if x^act(g,x)^act(compose(g,g),x)==0])
        c=0
        for xs in product(*triples):
            if not all(((x^xs[0])>>1)&1==0 for x in xs):
                continue
            need(any(all(x==v^act(g,v) for x,g in zip(xs,generators)) for v in full),'coboundary')
            c+=1
        need(c==n//2,'H1')
        sw=(1,0)+tuple(range(2,b))
        # possible lift values on a transposition centralizing the distant simple reflections
        distant=[]
        for i in range(2,b-1):
            v=list(range(b))
            v[i],v[i+1]=i+1,i
            distant.append(tuple(v))
        candidates={x for x in full if x==act(sw,x) and all(act(g,x)==x for g in distant)}
        need(any(x not in even for x in candidates)==(b%2==1),'tied section')
        for x in full:
            if x in even:
                continue
            need(all(((x^act(sw,y)) in even)==(y not in even) for y in full),'tied closure')
        return c


    def budgets():
        for i in range(101):
            x=Q(i,100)
            need(x*x+3*min(x,1-x)**2<=1,'line budget')
        def phase(x,y):
            return (-1)**((x>>1)&y)
        for x,y,z in product(range(4),repeat=3):
            need(phase(x,y)*phase(x^y,z)==phase(y,z)*phase(x,y^z),'multiplier')
            need((phase(x,y)!=phase(y,x))==(0<x!=y>0),'commutator')
        for p in range(33):
            for q in range(p+1):
                u,v=Q(p,32),Q(q,32)
                need(5*(u*u+v*v)+25*u*u*v*v-3*(u*u+v*v+3*u*u*v*v)
                     -2*(u**3+3*u*v*v)==2*u*u*(1-u)+2*v*v*(1-3*u+8*u*u),'four')
        need(7**6*3**4<=25**5 and 5**6*9**5<=89**5,'triangle chord')
        need(4*(Q(16,3)-3*Q(148,100))*Q(16,3)>=(2*Q(196,100))**2,'triple budget')
        need(4**111<=Q(26,5)**100 and 5**111<=Q(91,15)**100,'star')




    @lru_cache(None)
    def restrict_three(shape):
        # Branch along corners. The three numbers count paths ending at 3,21,111.
        if sum(shape)==3:
            return tuple(int(shape==p) for p in ((3,),(2,1),(1,1,1)))
        sums=[0,0,0]
        for i,x in enumerate(shape):
            if i+1==len(shape) or shape[i+1]<x:
                a=list(shape)
                a[i]-=1
                for j,c in enumerate(restrict_three(tuple(y for y in a if y))):
                    sums[j]+=c
        return tuple(sums)


    def sector_tests():
        # Identical packet copies, with a 3 by 3 positive integer Gram and
        # mutually orthogonal private coordinates common to the two copies.
        C=[[5,3,2],[3,6,1],[2,1,6]]
        # C is also a Gram by strict positive definiteness of its leading minors.
        G=list(permutations(range(3)))
        need(C[0][0]*C[1][1]>C[0][1]**2 and scalar(C,G,sign)>0,'Gram minors')
        D=permanent([r+r for r in C]*2)
        P=permanent(C)
        count=alternating=0
        for n in range(5,20):
            for a in parts(n):
                f=dim(a)
                r,s,t=restrict_three(a)
                need(r+2*s+t==f,'branching count')

                def character(g):
                    return r+t*sign(g)+s*(sum(i==x for i,x in enumerate(g))-1)
                def calc(group,split):
                    diag=scalar(C,group,character)
                    hs=sum(character(compose(inv(g),h))*perm_val(C,g)*perm_val(C,h)
                           for g,h in product(group,repeat=2))
                    need(0<=diag<=f*P and 0<=hs*split<=diag**2,'HS budget')
                    need(diag**2+hs*split<=f*f*D*2**(n-3),'packet budget')
                    return Q(hs*split,f*f)

                b=calc(G,1)
                count+=1
                if a>=transpose(a):
                    split=1+(a==transpose(a))
                    if split==2:
                        need(f%2==0 and (r+t-s)%2==0,'split values')
                    calc([g for g in G if sign(g)==1],split)
                    alternating+=split
                need(P*P+b<=D*2**(n-3),'maximum test')
        return count,alternating


    def mulmod(rows, word, modulus):
        return tuple(sum(r[i]*word[i] for i in range(len(word)))%modulus for r in rows)


    def affine_tests():
        for p,d in ((2,1),(3,1),(2,2)):
            V=list(product(range(p),repeat=d))
            mats=set()
            for rows in product(V,repeat=d):
                out=tuple(V.index(mulmod(rows,v,p)) for v in V)
                if len(set(out))==len(V):
                    mats.add(out)
            affine=set()
            for g in mats:
                for v in V:
                    affine.add(tuple(V.index(tuple((a+b)%p for a,b in zip(V[j],v))) for j in g))
            need(len(affine)==factorial(len(V)),'affine classification')
            if d==2:
                need(len(mats)==6 and sum(cycles(g)==(3,1) for g in mats)==2,'local rotations')
        # Exercise the actual tied sign filter and all its frequencies.
        for b in (5,6,7,8):
            for outer in (0,1):
                for freq in (0,1):
                    values=[(i+1,(-1)**i*(i+2)) for i in range(b)]
                    even=sum(mul(values[i][v] for i,v in enumerate(w))*(-1)**(freq*sum(w))
                             for w in product(range(2),repeat=b) if sum(w)%2==outer)
                    need(2*even==sum((-1)**(k*outer)*mul(a+(-1)**(freq+k)*c for a,c in values)
                                       for k in (0,1)),'tied Fourier')
        # The only exceptional order-three centralizer collision in the range used.
        need([(n,k) for n in range(5,20) for k in range(2,n//3+1)
              if 3**k*factorial(k)*factorial(n-3*k)==3*factorial(n-3)]==[(6,2)],'outer twist')
        # Explicit 4x4 block-diagonal cross-Gram for D8: first block Hadamard, second block I_2 gives J=0, U=2.
        C_d8=[[1,1,0,0],[1,-1,0,0],[0,0,1,0],[0,0,0,1]]
        D8_perms=[p for p in permutations(range(4)) if p[0]//2==p[1]//2]
        need(len(D8_perms)==8,'D8 size')
        need(sum(mul(C_d8[r][p[r]] for r in range(4)) for p in D8_perms)==0,'D8 signed zero')
        need(sum(mul(abs(C_d8[r][p[r]]) for r in range(4)) for p in D8_perms)==2,'D8 unsigned two')


    for s in ("assert 1", "v=1/2", "v=0.5", "v=1j", "exec(\"x\")", "import os"):
        expect_error("import" if s == "import os" else "AST", syntax_audit, s)
    expect_error("fourth line", need, 3*min(Q(1, 2), Q(1, 2))**2 + Q(1, 2)**2 + Q(1, 100) <= 1, "fourth line")
    expect_error("not closed", need, span([3, 5]) == {0, 3, 5}, "not closed")
    expect_error("wrong twist", need, sign((1, 0)) == 1, "wrong twist")
    expect_error("log domain", ln, 0)
    cells = table()
    edges = check_edges(dual_grid(cells))
    r3 = radial_rows(cells, 3)
    r4 = radial_rows(cells, 4)
    j4 = combined(cells)
    budgets()
    f3, f4 = coset_audit(3), coset_audit(4)
    bdims = [code_audit(b) for b in range(5, 9)]
    for n in (2, 3, 4):
        small_tables(n)
    affine_tests()
    part_info = diagrams()
    sec_info = sector_tests()
    print("[M1 Assembly] radial intervals", len(cells), "edge boxes", edges)
    print("[M1 Assembly] single rows", r3, r4, "joint rows", j4)
    print("[M1 Assembly] frames", f3, f4, "binary dimensions", bdims)
    print("[M1 Assembly] partitions", part_info, "sectors 5-19", sec_info, "controls 12")


def verify_quintic_fifth_norm():
    def lower_neglog(x):
        require(0 < x <= 1, "log argument")
        v = Q(1 - x, 1 + x)
        return 2 * sum(Q(v ** j, j) for j in range(1, 64, 2))


    # Coefficients in increasing order. Substituting w=(a+b*t)/(1+t)
    # keeps a degree-seven polynomial upon clearing (1+t)^7.
    def plus(*args):
        out = [0] * max(map(len, args))
        for p in args:
            for k, v in enumerate(p):
                out[k] += v
        return out


    def times(*args):
        out = [1]
        for p in args:
            row = [0] * (len(out) + len(p) - 1)
            for j, v in enumerate(out):
                for k, w in enumerate(p):
                    row[j+k] += v * w
            out = row
        return out


    def scaled(c, p):
        return [c * x for x in p]


    GAMMA = Q(578, 1000)
    PANELS = (
        (0, 10, 8, 20149, 12044, 684),
        (10, 16, 13, 15293, 14473, 361),
        (16, 24, 20, 10986, 15612, 389),
        (24, 33, 29, 7270, 13121, 33),
        (33, 38, 36, 5108, 9867, 58),
        (38, 40, 39, 4307, 8439, 17),
    )


    def gamma_check(bound):
        h = sum(Q(1, k) for k in range(1, 9))
        require(h - lower_neglog(Q(2, 17)) < bound, "Euler bound")


    def small_check(c):
        # t^2 exp(-t) <= 4 exp(-2) < 5/9.
        require(4 < Q(5, 9) * sum(Q(1, factorial(j)) for j in range(5)) ** 2,
                "exponential tail")
        require(Q(12, 7) - Q(9, 8) >= c, "origin budget")


    def panel(row, gamma=GAMMA):
        i, j, k, m, n, floor_certificate = row
        a, b, c = Q(i, 60), Q(j, 60), Q(k, 60)
        qc = c*c + Q((1-c)**4, 2)
        require(Q(m, 10000) <= lower_neglog(c), "first tangent")
        require(Q(n, 10000) <= lower_neglog(qc), "second tangent")
        u, y, z = [1, 1], [a, b], [1-a, 1-b]
        s = plus(times(z, u), times(y, y))
        q = plus(times(y, y, u, u), scaled(Q(1, 2), times(z, z, z, z)))
        t1 = plus(scaled(1 + Q(m, 10000), u), scaled(-Q(1, c), y))
        t2 = plus(scaled(1 + Q(n, 10000), times(u, u, u, u)),
                  scaled(-Q(1, qc), q))
        d = plus(scaled(Q(1, 2), times(y, y, u, u, u)),
                 scaled(Q(1, 6), times(y, y, y, u, u)),
                 scaled(-Q(1, 10), times(y, y, y, y, y)),
                 scaled(-gamma, times(u, u, u, u, u)))
        p = plus(times(plus(scaled(2, s), scaled(4, times(y, u))),
                       t1, u, u, u, u),
                 times(s, t2, u), scaled(-4, times(z, u, u, u, u, u, u)),
                 scaled(4, times(s, d)))
        require(len(p) == 8, "degree")
        low = min(Q(x, comb(7, l)) for l, x in enumerate(p))
        require(low > 0 and 10000 * low >= floor_certificate,
                "polynomial coefficients")
        # Eight values identify the cleared polynomial of degree at most seven.
        for t in range(8):
            w = Q(a+b*t, 1+t)
            sw = 1 - w + w*w
            qw = w*w + Q((1-w)**4, 2)
            test = ((2*sw+4*w)*(Q(m, 10000)+1-Q(w, c)) +
                    sw*(Q(n, 10000)+1-Q(qw, qc)) - 4*(1-w) +
                    4*sw*(Q(w*w, 2)+Q(w**3, 6)-Q(w**5, 10)-gamma))
            require(sum(v*t**l for l, v in enumerate(p)) == (1+t)**7*test,
                    "homogenization")
        return 10000 * low // 1


    def cover(panels):
        end = 0
        for i, j, k, m, n, floor_certificate in panels:
            require(i == end and i < k < j and floor_certificate > 0, "coverage")
            end = j
        require(end == 40, "coverage")
        return [panel(row) for row in panels]


    def fifth(p, d):
        return Q(abs(p+d)**5 + abs(p-d)**5, 32)


    def profile(p, d, cap=1):
        require(fifth(p, d) <= cap**5 * p**3, "diagonal profile")


    def cap_test(cap):
        require(fifth(3, Q(2, 3)) <= (3*cap)**5, "large packet")


    def shape_switch(v):
        p = 1+10*v**2+20*v**3+45*v**4+44*v**5
        d = (1+4*v)*(1-v)**4
        require(p < Q(11, 5), "permanent switch")
        require(d <= Q(2, 3), "determinant switch")


    A = Q(73, 100)
    CAP = Q(5, 8)


    def frame_check(a):
        require(a**5 * factorial(5)**2 <= 5**5, "frame constant")


    def discount(c_p, c_d, bound):
        # [C^(2/5) / (1+c)^(1/5)]^2 <= bound, in fifth powers.
        require(factorial(5)**4 <= bound**5 * (1+c_p)**2 * 5**10,
                "P discount")
        require(1 <= bound**5 * (1+c_d)**2, "D discount")


    def endpoint(h, a=A, cap=CAP):
        m, n = h.numerator, h.denominator
        require((3*h*Q(cap, a)**2)**m * Q(3*(1-h), 2)**(n-m) < 1,
                "entropy endpoint")


    def constants():
        frame_check(A)
        discount(sum(comb(5, j) for j in range(1, 6)), 5, Q(1, 2))
        require(A > CAP and Q(1, 3) < CAP < 1, "ordering")
        for h in (Q(1, 3), CAP):
            endpoint(h)
        shape_switch(Q(1, 4))
        for p, d in ((1, 1), (Q(11, 5), 1), (Q(11, 5), Q(2, 3)), (3, Q(2, 3))):
            profile(p, d)
        cap_test(CAP)
        require(Q(1, 3) == Q(1, 1+Q(4, 2)), "moving threshold")
        # Check the equal-correlation polynomial, parity expansion and
        # the pattern counts in the tensor shuffle.
        der = [0] * 6
        for pi in permutations(range(5)):
            der[sum(i != j for i, j in enumerate(pi))] += 1
        require(der == [1, 0, 10, 20, 45, 44], "derangements")
        require(sum(comb(5, k)**2 for k in range(6)) == comb(10, 5), "shuffle")
        require([comb(5, k) for k in range(0, 6, 2)] == [1, 10, 5], "parity")
        require(120**4 > 9**5, "full diagonal obstruction")


    # Independent examples. No example is an assumption of the general result.
    FINE = 10**13


    def bracket(x, n, scale=FINE):
        require(x >= 0, "radical argument")
        m = x * scale**n // 1
        if n == 2:
            a = isqrt(m)
        else:
            a, b = 0, 1 << ((m.bit_length()+n-1)//n)
            while b-a > 1:
                k = (a+b)//2
                if k**n <= m:
                    a = k
                else:
                    b = k
        lo, hi = Q(a, scale), Q(a+1, scale)
        require(lo**n <= x < hi**n, "radical endpoints")
        return lo, hi


    def permanent(rows):
        values = {0: 1}
        for row in rows:
            nxt = {}
            for used, wt in values.items():
                for j, x in enumerate(row):
                    bit = 1 << j
                    if used & bit == 0 and x:
                        nxt[used | bit] = nxt.get(used | bit, 0) + wt*x
            values = nxt
        return values.get((1 << len(rows))-1, 0)


    def add(u, v):
        return u[0]+v[0], u[1]+v[1]


    def multiply(u, v):
        a, b = u
        c, d = v
        return a*c-b*d, a*d+b*c-b*d


    def conjugate(u):
        return u[0]-u[1], -u[1]


    def unscaled_unitary():
        # Entries of 2U in Z[w] with w^2 + w + 1 = 0.
        a = [(0, 0), (1, 0), (0, 1), (0, 1), (1, 0)]
        return [[a[(j-i) % 5] for j in range(5)] for i in range(5)]


    def switch_pair(min_gain):
        # Permanent of twice the Gram of I,U. The second index records the
        # number of arrows from the first packet into the second packet.
        u = unscaled_unitary()
        eye = [[(2*(i == j), 0) for j in range(5)] for i in range(5)]
        rows = [eye[i]+u[i] for i in range(5)]
        rows += [[conjugate(u[j][i]) for j in range(5)]+eye[i] for i in range(5)]
        values = {(0, 0): (1, 0)}
        for i, row in enumerate(rows):
            nxt = {}
            for (used, k), wt in values.items():
                for j, x in enumerate(row):
                    bit = 1 << j
                    if used & bit == 0 and x != (0, 0):
                        pos = (used | bit, k + (i < 5 <= j))
                        nxt[pos] = add(nxt.get(pos, (0, 0)), multiply(wt, x))
            values = nxt
        layers = [values.get((1023, k), (0, 0)) for k in range(6)]
        require(all(v == 0 and s >= 0 for s, v in layers), "real exchanges")
        layers = [Q(s, 1024) for s, v in layers]
        require(layers[0] == 1 and layers[1] == 5 and layers[5] == Q(1, 16),
                "switch layers")
        require(sum(layers) == Q(121, 8), "switch norm")
        require(sum(layers) >= 1+min_gain, "switch coefficient")
        return layers


    def occupations(rows):
        for i, r in enumerate(rows):
            for j, s in enumerate(rows):
                inner = (0, 0)
                for x, y in zip(r, s):
                    inner = add(inner, multiply(x, conjugate(y)))
                require(inner == (4*(i == j), 0), "unitary")
        halves = [(0, 0), (0, 0)]
        for perm in permutations(range(5)):
            v = (1, 0)
            for i, j in enumerate(perm):
                v = multiply(v, rows[i][j])
            k = sum(x > y for j, x in enumerate(perm) for y in perm[j+1:]) % 2
            halves[k] = add(halves[k], v)
        require(halves == [(0, -12), (0, 20)], "parity sums")
        coeffs = {}
        for word in product(range(5), repeat=5):
            v = (1, 0)
            for j, x in enumerate(word):
                v = multiply(v, rows[x][j])
            alpha = tuple(word.count(i) for i in range(5))
            coeffs[alpha] = add(coeffs.get(alpha, (0, 0)), v)
        weights = {}
        for alpha, v in coeffs.items():
            if v != (0, 0):
                mass = Q(multiply(v, conjugate(v))[0], 4**5)
                for j in alpha:
                    mass *= factorial(j)
                key = tuple(sorted((j for j in alpha if j), reverse=True))
                weights[key] = weights.get(key, 0) + mass
        require(weights == {(4, 1): Q(15, 32), (2, 2, 1): Q(15, 32),
                            (1,)*5: Q(1, 16)}, "occupations")
        return weights


    def seventh_cosines():
        def poly(x):
            return 8*x**3 + 4*x*x - 4*x - 1

        out = []
        for k in (623, -223, -901):
            l, h = Q(k, 1000), Q(k+1, 1000)
            require(poly(l)*poly(h) < 0, "cosine sign")
            for _ in range(46):
                m = Q(l+h, 2)
                if poly(l)*poly(m) < 0:
                    h = m
                else:
                    l = m
            require(poly(l)*poly(h) < 0, "cosine enclosure")
            out.append((l, h))
        return out


    def eisenstein():
        c, t = Q(19, 50)**2, Q(19, 50)**5
        s = c**7+(1-c)**7
        p = Q(c**7, s)
        inc = -1
        weights = occupations(unscaled_unitary())
        factor = [0] * 6
        for alpha, mass in weights.items():
            polynomial = [mass]
            for k in alpha:
                polynomial = times(polynomial, [1, k])
            factor = plus(factor, polynomial)
            for k in alpha:
                mass *= 1+(comb(7+k, 7)-1)*p
            inc += mass
        require(factor == switch_pair(5), "independent switch layers")
        require(763591 < inc * 10**9 < 763592, "physical increment")
        require((factorial(7)*s)**5 > factorial(8), "eight-packet cut")
        extreme = []
        boxes = seventh_cosines()
        for k in (0, 1):
            v = [FINE] + [int(FINE*bracket((1-2*c*(1-c)*(1-x[k]))**5, 2)[k])
                          for x in boxes]
            a = [[v[min(abs(i-j), 7-abs(i-j))] for i in range(7)] for j in range(7)]
            base = permanent(a)
            moves = permanent([[0]+[FINE]*7] + [[FINE]+row for row in a])
            require(Q(55, 1000) < 7*t < Q(56, 1000) and
                    Q(279, 100) < Q(2*sum(v[1:]), FINE) < Q(28, 10),
                    "rank ten rows")
            extreme.append((base, moves))
        lower = t*t*Q(extreme[0][1], FINE*extreme[1][0])
        upper = t*t*Q(extreme[1][1], FINE*extreme[0][0])
        a, b = bracket(Q(3, 8)**5 + Q(5, 8)**5, 5)
        require(766443 < lower*10**9 <= upper*10**9 < 766445, "T increment")
        require(308495 < lower*a*a*10**9 < upper*b*b*10**9 < 308496 and
                upper*b*b < inc < lower, "N increment")
        return lower*a*a*10**9 // 1, inc*10**9 // 1, lower*10**9 // 1


    def one_plus_rank_one(weights):
        # Permanent of diag(1-w_i^2) + w w^t.
        coeffs = [1]
        for w in weights:
            coeffs = times(coeffs, [1-w*w, w*w])
        return sum(factorial(k)*x for k, x in enumerate(coeffs))


    def anisotropic_and_35():
        a, b = Q(99, 100), Q(19, 100)
        t = a*b
        low, high = bracket(Q(1, 16), 5)
        require((a+b, a+t, b+t) == (Q(118, 100), Q(11781, 10000), Q(3781, 10000)),
                "three row sums")
        for size in (3, 35):
            w = [1, a, b] + [Q(1, 10000)]*(size-3)
            z = one_plus_rank_one(w)
            fixed = one_plus_rank_one(w[:1]+w[2:])
            require(1 < fixed < fixed + low**2*(z-fixed) <
                    fixed + high**2*(z-fixed) < z < factorial(size),
                    "rotation comparison")
            plane = Q(factorial(size+1)*factorial(size-1), 2)
            require(plane*factorial(size)**2*z > factorial(size), "plane norm")
            if size == 3:
                require(z == 1+a*a+b*b+t*t+2*a*b*t, "triangle")
            else:
                r = b*(sum(w)-b)
                require(Q(35, 100) < r < Q(55, 100) and r-b < Q(22, 100),
                        "attachment row")
        n_floor = (fixed+low**2*(z-fixed))*10**6 // 1
        require((fixed+high**2*(z-fixed))*10**6 < n_floor+1, "35 bracket")
        require((z*10**6 // 1, n_floor) == (2122346, 1394427), "35 values")
        return z*10**6 // 1, n_floor


    def leaf_norm(m, density):
        return Q(factorial(5*m), factorial(5)**m)*density**m


    def many_leaves():
        m = 625
        h, d = Q(1, 10000), Q(1, 4)
        z2 = Q(120, 5**5)*h
        require(m*m*z2 == Q(3, 2), "common direction")
        require((m-1)*h+Q(1, 100) < Q(35, 100), "leaf row")
        # L is the leaf permanent. J is the sum of its open minors.
        # Work in units of h^m for L and of h^(m-1) for J.
        l, j, falling = 0, 0, 1
        for k in range(m+1):
            term = falling * 9999**(m-k)
            l += term
            j += k*term
            falling *= m-k
        l *= h**m
        j *= h**(m-1)
        z = (1+d*d)*l+z2*j
        lo, hi = bracket(Q(1, 16), 5)
        nlo = lo**m*((1+lo*lo*d*d)*l+lo*z2*j)
        nhi = hi**m*((1+hi*hi*d*d)*l+hi*z2*j)
        require(0 < nlo < nhi < 1 < z < 3**627 and z*10**6 // 1 == 1067229,
                "leaf prices")
        det = (1+h)**(m-1)*((1-d*d)*(1-(m-1)*h)-m*z2)
        require(Q(93, 100) < det and z*det <= 1, "cycle determinant")
        require(leaf_norm(m, h) > 3**627, "leaf monomial")
        require(7**5 > 9999 and 1 + Q(3125, 64) > 32, "directional variance")
        require(sum(Q(5**i, factorial(i)) for i in range(8)) > 120,
                "factorial log")
        require(3125*(Q(10, 3)-GAMMA-1)-625*5 > 627*2, "directional gain")
        return z*10**6 // 1


    def tiny_pair_and_transition():
        t = Q(1, 10**5)
        physical = sum(comb(5, k)**2*Q(1, 100)**k for k in range(6))
        require(physical == Q(permanent([[1 if (i < 5) == (j < 5) else Q(1, 10)
                                         for j in range(10)] for i in range(10)]),
                              120**2), "paired roots")
        require(physical > 1+Q(25, 100) > 1+t*t and fifth(t, 0) == Q(t**5, 16),
                "tiny pair")
        require(physical == Q(12601002501, 10**10) < 2, "tiny averaged gain")
        require(sum(Q(19, 10)**k * Q(1, factorial(k)) for k in range(7))
                > Q(13, 2), "covariance log")
        require(Q(65, 11)*Q(19, 10)-5-Q(5, 3) < 4+Q(14, 23),
                "uniform covariance gap")
        h = Q(1, 16)
        require(Q(574349, 10**6)**5 < h < Q(574350, 10**6)**5, "pure edge")
        e, r = Q(26, 1000), Q(34, 100)
        d, p = 1-e, 1+e
        eta5 = Q(fifth(p, d), p**5)
        require(eta5 == Q(60916180061, 69257922561), "shape value")
        require(e > Q(1, 40) and r < Q(35, 100) and
                eta5**2*(1+r*r)**5 > 1 and eta5**2 > (1-r*r)**5,
                "diagonal-only obstruction")
        require((1-t*t)*physical > 1, "tiny determinant")
        return physical, eta5, r


    def controls(physical, eta5, r):
        u = unscaled_unitary()
        u[0][2] = (1, 0)
        corrupt = PANELS[-1]
        checks = [
            ("Euler bound", gamma_check, (Q(577, 1000),)),
            ("origin budget", small_check, (Q(3, 5),)),
            ("coverage", cover, (PANELS[:2]+PANELS[3:],)),
            ("first tangent", panel, (corrupt[:3]+(4310, 8439, 17),)),
            ("second tangent", panel, (corrupt[:3]+(4307, 8450, 17),)),
            ("polynomial coefficients", panel, (corrupt, Q(59, 100))),
            ("frame constant", frame_check, (Q(74, 100),)),
            ("P discount", discount, (24, 5, Q(1, 2))),
            ("D discount", discount, (31, 4, Q(1, 2))),
            ("permanent switch", shape_switch, (Q(26, 100),)),
            ("determinant switch", shape_switch, (Q(23, 100),)),
            ("diagonal profile", profile, (Q(23, 10), 1)),
            ("large packet", cap_test, (Q(62, 100),)),
            ("entropy endpoint", endpoint, (CAP, Q(71, 100))),
            ("unitary", occupations, (u,)),
            ("switch coefficient", switch_pair, (15,)),
            ("diagonal shortcut", require,
             (eta5**2*(1+r*r)**5 <= 1, "diagonal shortcut")),
            ("lost factorial", require,
             (factorial(625) > 3**627 * 1200000**625, "lost factorial")),
            ("missing exchanges", require,
             (physical == 1+Q(25, 100), "missing exchanges")),
        ]
        rejected = 0
        for expected, operation, args in checks:
            try:
                operation(*args)
            except RuntimeError as exc:
                require(exc.args == (expected,), "unexpected rejection")
                rejected += 1
            else:
                raise RuntimeError("mutation accepted: " + expected)
        require(rejected == len(checks) and rejected >= 10, "control count")
        return rejected

    examples = tiny_pair_and_transition()
    eis = eisenstein()
    a35 = anisotropic_and_35()
    ml = many_leaves()
    gamma_check(GAMMA)
    small_check(Q(1, 2))
    cov = cover(PANELS)
    constants()
    nctrl = controls(*examples)
    print("[M2 Quintic N5] tiny pair R", examples[0], "| rank 10 floors", *eis)
    print("[M2 Quintic N5] 35 T,N floors", *a35, "| 625 leaves T floor", ml)
    print("[M2 Quintic N5] six degree-7 panels", *cov, "| controls", nctrl)


def verify_alternating_quartic():
    fac = factorial
    words = iter_product
    U=10**12
    def ceil(n,d):
        return -((-n)//d)
    def low(x):
        return x.numerator*U//x.denominator
    def high(x):
        return ceil(x.numerator*U,x.denominator)
    def dn(a,b):
        return a*b//U
    def up(a,b):
        return ceil(a*b,U)
    def root(x):
        return isqrt(x*U)
    def rt(x):
        return root(x)+1

    def series(n,d):
        z=(n-d)*U//(n+d)
        t=dn(z,z)
        v=z
        s=0
        for j in range(1,32,2):
            s+=v//j
            v=dn(v,t)
        return 2*s
    L2=series(2,1)
    TABLE=tuple(series(i,512) for i in range(512,1024))
    def logs(n,d=U):
        require(n>0 and d>0,'log domain',n,d)
        if n<d:
            a,b=logs(d,n)
            return -b,-a
        k=n.bit_length()-d.bit_length()
        if n<d<<k:
            k-=1
        # Factor out a dyadic grid value. The residual atanh argument is below 1/1024.
        r=d<<k
        num=n<<9
        i=num//r
        den=i*r
        z=(num-den)*U//(num+den)
        a=TABLE[i-512]+k*L2+2*(z+z**3//(3*U*U))
        return a,a+64*(k+1)+8
    def check_log():
        require(2*U<5*1024**3*(1024**2-1))
        require(2*9*U<33*3**33*8)
        require(2*Q(1,9)+1+Q(5,9)<2)
        require(2*(16+2*(1+Q(15,3)))+1<=64)
        n=256
        harm=sum(Q(1,j) for j in range(1,n+1))
        require(harm-Q(logs(n,1)[0],U)-Q(1,2*(n+1))<Q(57723,100000))
    GAM=57723*U//100000

    def polynomial_sum(*terms):
        s=[Q(0)]*max(len(arr) for _,arr in terms)
        for c,arr in terms:
            for i,x in enumerate(arr):
                s[i]+=c*x
        return s


    def product(a,b):
        s=[Q(0)]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                s[i+j]+=x*y
        return s


    def bernstein(a,left,right):
        n=len(a)-1
        b=[sum(a[i]*comb(i,j)*left**(i-j)*(right-left)**j
               for i in range(j,n+1)) for j in range(n+1)]
        return [sum(b[j]*Q(comb(k,j),comb(n,j)) for j in range(k+1)) for k in range(n+1)]


    def positive(a,left,right,strict=False):
        b=bernstein(a,left,right)
        require(min(b)>0 if strict else min(b)>=0,'polynomial',a,b)


    def alternating():
        # Check the actual ordinary-dominance expressions, including endpoints.
        one=[Q(1)]
        for j in range(3):
            if j==2:
                s=[2,1]
                r=[0,1]
                start,end=0,4
            else:
                s=[Q(2,3),0,Q(1,3)]
                r=[-Q(4,27),0,Q(3,27),-Q(1,27)]
                start,end=j,j+1
            s2=product(s,s)
            d=polynomial_sum((1,s),(-1,one),(-2,r),(-Q(1,6),s2)) if j else [0]
            a=polynomial_sum((1,one),(1,d),(5,r))
            bound=product(s,polynomial_sum((Q(1,9),s2),(-Q(2,3),d),(Q(2,3),s),
                                           (-Q(2,3),one),(-Q(4,3),r)))
            gap=polynomial_sum((1,product(a,a)),(-1,bound))
            positive(a,start,end,True)
            positive(gap,start,end)
            co=bernstein(gap,start,end)
            require(all((z>0) if (j,i) not in ((1,len(co)-1),(2,0)) else (z==0) for i,z in enumerate(co)))
        print('Alternating ordinary inequality, 3 polynomial intervals')


    # h,d,a are in thousandths, lambda in ten-thousandths.
    ROWS = ((173,48,875,0), (180,48,875,10), (190,48,874,60),
            (200,48,872,151), (215,44,867,330), (230,36,866,560),
            (246,34,840,850), (270,29,825,1310), (290,24,825,1700),
            (320,20,825,2250), (340,20,825,2650))
    KLOW = 2059*U//1000
    KBASE = 164*U//100


    def kernel():
        # Integral improvement at cap r=1/4
        c=Q(1,4)
        require(c*(Q(94,100)-c)==Q(1725,10000))
        require(2*c**3*Q(1,3)==Q(1,96))
        require(Q(94,100)*c-3*c*c*Q(1,8)>=Q(2115,10000))
        require(2*U >= KLOW*Q(971,1000))
        h=Q(173,1000)
        t=Q(17,100)
        require(Q(971,1000)*h<t)
        require(8*h*t-4*Q(971,1000)*h*h>=2*Q(KLOW,U)*t*t)
        require(1>2*Q(48,1000)*h)
        cuts=0
        for H,D,A,B in ROWS:
            h,d,a,l=Q(H,1000),Q(D,1000),Q(A,1000),Q(B,10000)
            require((Q(138,100)+l)*a>=1)
            require(max(0,h-Q(1725,10000)-d*h*h)**2 <= l*(a*h*h+Q(1,96)),H)
            require((Q(69,100)+l)*(a+Q(2115,40000*h*h))>=1,H)
            # mixed eigenvalues, outside [0,3] the parabola is nonpositive
            require(3*a>2)
            stack=[(Q(0),Q(3))]
            while stack:
                left,right=stack.pop()
                v=min(right,max(left,Q(1,a)))
                n=2*v-a*v*v-Q(94,100)-l
                if n<=0 or 4*d*(Q(2115,10000)*left*left-h*h)>=n*n:
                    cuts+=1
                    continue
                require(right-left>Q(1,10**7),H,left,right)
                mid=(left+right)*Q(1,2)
                stack.extend(((left,mid),(mid,right)))
        print('Matching activity',len(ROWS),'rows,',cuts,'mixed intervals')


    # Spectral radius and deletion estimates
    M = 7*U//10
    Z = 4*U//10
    E = 49*U//100


    def time_table(steps):
        # Each row is an upper weight and lower a,c in the integral.
        m=Q(M,U)
        total=0
        rebate=Q(0)
        table=[]
        for j in range(steps):
            l=Q(j,steps)
            h=Q(j+1,steps)
            pi=1+(m*h)**2
            d=1+(pi-1)*Q(1,2*pi)
            g=Q(1,pi*(d+1))+Q(1,d+h*Q(Z,U))
            rebate+=(h**4-l**4)*Q(1,4*pi**3*(d+1)*d*d)
            a=low(g*l*l*Q(1,1-m*l))
            c=low(l*(Q(1,m)+l)*Q(1,1-m*l))
            r=(1-l*m)*Q(1,1-h*m)
            w=high((Q(logs(r.numerator,r.denominator)[1],U)-(h-l)*m)*Q(1,m*m))
            require(w>0)
            table.append((w,a,c))
            total+=w
        require(total*2<KLOW)
        print('Time cells',steps,'mass upper',total,'rebate lower',low(rebate))
        return table,low(rebate)


    def grid(steps=1200):
        times,rebate=time_table(steps)
        # chosen b=(1+a*x)/(1+(a+c)*x), evaluated without rounding
        mesh=[i*U//1000 for i in [0,3,6,9,12,16,20,25,30,36,42,48,55,62,70,78,87,
            96,106,116,126,137,148,160,173,186,200,215,230,246,262,280,299,318,
            338,360,383,407,433,460,490]]
        cells=[]
        for x in mesh:
            part=[]
            for w,a,c in times:
                h=U*U+a*x
                f=h+c*x
                part.append((ceil(w*h*h,f*f),a,ceil(w*c*x*U*U,f*f)))
            cells.append([sum(ceil(z*U*U,U*U+a*y)+b for z,a,b in part)
                          -dn(rebate,y) for y in mesh])
        for i in range(len(mesh)):
            for j in range(len(mesh)):
                v=cells[i][j]
                if i:
                    require(v<=cells[i-1][j],'x monotonicity',i,j)
                if j:
                    require(v<=cells[i][j-1],'y monotonicity',i,j)
        def value(x,y):
            i=min(len(mesh)-2,bisect_right(mesh,x)-1)
            j=min(len(mesh)-2,bisect_right(mesh,y)-1)
            a,b=mesh[i],mesh[i+1]
            c,d=mesh[j],mesh[j+1]
            f=(b-x)*((d-y)*cells[i][j]+(y-c)*cells[i][j+1])
            g=(x-a)*((d-y)*cells[i+1][j]+(y-c)*cells[i+1][j+1])
            return ceil(f+g,(b-a)*(d-c))
        return value


    # Tangent parameters for the matching bound
    PAR=[(8*h*U//1000,4*(a+2*d)*h*h*U//10**9,l*U//10000) for h,d,a,l in ROWS]


    def kgap(t,T,p,P,B):
        k=KLOW if T<=17*U//100 else 0
        if t:
            for h,g,l in PAR:
                z=g+up(l,B)
                num=dn(h,t)-z
                if num<=2*up(k,p):
                    continue
                k=max(k,min(num*U//(2*p),(dn(h,T)-z)*U//(2*P)))
        return k


    def floor_logbase(x):
        y=up(2*KBASE,x)
        if y==0:
            return KBASE
        return KBASE*logs(U+y)[0]//y


    def spectral():
        H=dn(M,M-Z)
        require(2*H+up(H,H)<3*dn(Z,Z))
        upper=grid()
        cover(upper,Z)

    def cover(upper,limit):
        stack=[(0,17*U//100,0,E,0,E),(17*U//100,limit,0,E,0,E)]
        leaves=0
        min_gap=U
        min_k=10*U
        while stack:
            t,T,x,X,y,Y=stack.pop()
            # x,y are the EXTERIOR energies e_i-t^2 and e_j-t^2
            p=dn(t,t)
            P=up(T,T)
            X=min(X,E-p)
            Y=min(Y,E-p)
            if x>X or y>Y or x>Y:
                continue
            V=X+Y
            H=up(M,M-t)
            A=min(H,ceil(V*U,2*(U-M)))
            B=P+up(H,H)+2*(A+up(T,H-A))
            k=kgap(t,T,up(t,t),P,B)
            left=right=None
            if k>=KBASE:
                left=floor_logbase(V+P)+(k-KBASE)*U//(up(U+up(k,V),U+up(k,V))+2*up(k,P))
                right=upper(x+p,y)+upper(y+p,x)
                if left>right:
                    leaves+=1
                    min_gap=min(min_gap,left-right)
                    min_k=min(min_k,k)
                    continue
            widths=[T-t,X-x,Y-y]
            w=max(widths)
            require(w>1000,'spectral',t,T,x,X,y,Y,k,B,left,right)
            idx=widths.index(w)*2
            q=[t,T,x,X,y,Y]
            mid=(q[idx]+q[idx+1])//2
            stack.append(tuple(q[:idx]+[mid]+q[idx+1:]))
            q[idx+1]=mid
            stack.append(tuple(q))
        print('Spectral 7/10 accepted boxes',leaves,'min gap',min_gap,'min k',min_k)

    O=(0,0)
    ONE=(1,0)
    def add(a,b):
        return a[0]+b[0],a[1]+b[1]
    def sub(a,b):
        return a[0]-b[0],a[1]-b[1]
    def mul(a,b):
        return a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1]
    def bar(a):
        return a[0],-a[1]
    def norm(a):
        return a[0]**2+a[1]**2
    def mag(a):
        m=isqrt(norm(a))
        require(m*m==norm(a),a)
        return m
    def even(p):
        return sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2==0
    def per(c,det=False):
        x=O
        for p in permutations(range(len(c))):
            m=ONE
            for r,k in enumerate(p):
                m=mul(m,c[r][k])
            x=sub(x,m) if det and not even(p) else add(x,m)
        return x
    def minor(c,S):
        return [[c[i][j] for j in S] for i in S]
    def psd(c):
        n=len(c)
        require(all(c[i][j]==bar(c[j][i]) for i in range(n) for j in range(n)), "non-Hermitian")
        for k in range(1,n+1):
            for S in combinations(range(n),k):
                v=per(minor(c,S),True)
                require(v[1]==0 and v[0]>=0,"indefinite input",S,v)


    orders=[(0,1,2,3),(0,2,3,1),(0,3,1,2)]
    def emul(a,b):
        # a_0 + a_1 omega
        return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]
    def eisenstein_sums(c):
        b=[O]*4
        for perm in permutations(range(4)):
            z=ONE
            for i,j in enumerate(perm):
                z=emul(z,c[i][j])
            b[0]=add(b[0],z)
            ind=next(k for k,q in enumerate(orders) if set(perm[:2]) in (set(q[:2]),set(q[2:])))
            if ind==0:
                b[1]=add(b[1],z)
            if even(perm):
                for k in (1,2):
                    b[1+k]=add(b[1+k],emul(z,(ONE,(0,1),(-1,-1))[k*ind%3]))
        return b

    # Geometric thresholds, clock weights, and the common covariance schedule.
    # U is the integer unit 10**12. Outward rounding is explicit.
    RAT=Q(1003,1000)
    D=low(RAT)
    BETA=831*U//1000
    LENGTH=785
    WIDTH=470
    POWER=[U]
    UPPER=[U]
    for _ in range(6*(LENGTH+WIDTH)+10):
        POWER.append(dn(POWER[-1],D))
        UPPER.append(up(UPPER[-1],D))
    CLOCK=[(U*U//UPPER[5*i]-ceil(U*U,POWER[5*i+5]),
            ceil(U*U,POWER[5*i])-U*U//UPPER[5*i+5]) for i in range(LENGTH)]
    K=[max(850*U//1000,min(535*POWER[2*i+1]//1000,284*U//100),
           47*POWER[2*i+1]//100) for i in range(LENGTH+WIDTH+2)]
    def audit_schedule():
        require(Q(BETA,U)**2 * RAT**4 <= Q(7,10),'threshold')
        require(min(a for a,b in CLOCK)>0,'clock')
        require(POWER[2*LENGTH]*47>=100*50*U,'tail')
        require(POWER[2*WIDTH]*47>=100*3*U,'outer tail')
        require(sum(k*b for k,(_,b) in zip(K,CLOCK))<115*U**2//100,'mean')
        require(min(K)>=85*U//100 and max(K[:LENGTH])<60*U,'schedule')
        require(60*Q(1,U)*Q(1,RAT-1)+Q(1,U)<Q(3,10**8),'rounded schedule')
        require(POWER[-1]>0 and (UPPER[-1]-POWER[-1])*10**7<POWER[-1],'powers')

    def scaled_arrays():
        # Before the last floor, these are 1000 U times the continued
        # schedule. Check monotonicity after division by tau**(2*j).
        pre = [max(850*U, min(535*POWER[2*j+1], 2840*U),
                   470*POWER[2*j+1]) for j in range(len(K))]
        require([x//1000 for x in pre] == K, "last floors")
        require(all(b*1000**2 <= a*1003**2 for a,b in zip(pre,pre[1:])),
                "scaled schedule")
        require(UPPER[2*(WIDTH-1)] < 17*U, "weak amplification")
        eps = Q(4,10**10)
        require(Q(1,U*(RAT-1))+Q(100,85*U) < eps and
                (1-eps)*RAT**4 > 1, "relative rounding")
        for j,k in enumerate(K):
            t = RAT**(2*j+1)
            ideal = max(Q(85,100), min(Q(535,1000)*t,Q(284,100)),Q(47,100)*t)
            require((1-eps)*ideal <= Q(k,U) <= ideal, "ideal comparison",j)
        # Independent prefix/suffix minima on the directed integer bounds.
        # At n+m >= LENGTH, K[n+m] is still a lower bound for the true tail.
        nw = ns = 0
        for n in range(LENGTH):
            best = None
            common = BETA*47*POWER[2*n+1]//(100*U)-30000
            for h in range(WIDTH):
                x = BETA*K[n+h]//UPPER[2*h]
                best = x if best is None else min(best,x)
                trial = BETA*(K[n+h]-30000)//UPPER[2*h]
                require(best >= max(trial,common), "weak prefix",n,h)
                nw += 1
            best = None
            for l in range(min(n,WIDTH-1),-1,-1):
                c = (826*U//1000)*POWER[6*l]
                x = c*K[n-l]//(U*U)
                best = x if best is None else min(best,x)
                trial = c*(K[n-l]-30000)//(U*U)
                require(best >= trial, "strong suffix",n,l)
                ns += 1
        require((nw,ns)==(368950,258735), "scaled coverage")
        print("scaled comparisons (weak, strong)",nw,ns,flush=True)

    def weight(val,w):
        return val*(w[0] if val>=0 else w[1])//U

    # x in [0.7825,1]. xi=x^2 b is bounded below by two lines.
    def shape_line(q):
        return min(1+Q(9,5)*(1-q),Q(59,50)+Q(19,50)*(Q(9,10)-q))

    def lines():
        require(Q(7825,10000)**4 < Q(3,8))
        for l,h,u in ((Q(7825,10000),Q(9,10),Q(19,50)),(Q(9,10),1,Q(9,5))):
            y=[shape_line(h)+h*u,-u,-1]
            a=polynomial_sum((9,[1,0,0,0,-2,0,0,0,1]),(-25,[0,0]+product(y,product(y,y))))
            positive(a,l,h)

    def gap2(y,b,hi):
        # upper/lower bound for Y^2 times second derivative, with b=kx.
        w=Q(U,y)
        z=Q(y,U)
        val=-1+3*w*w+2*w**3-3*w**5
        e=Q(logs(y)[hi],U)
        return val+Q(b,U)*(2*z*z*e-2*z*(z-1)-(z-1)**2)*(z-1)**(-3)

    def curvature(y,b):
        # Candidate for bisection only. Final signs are checked separately.
        w=U*U//y
        return -U+dn(dn(w,w),3*U+2*w-3*dn(dn(w,w),w))+b*(
            2*y*y*logs(y)[0]-(3*y-U)*(y-U)*U)//(y-U)**3

    def fvalue(y,x,b):
        # Lower bound for F/4 at Y=y/U. x is exact, b rounds kx up.
        ln=logs(y)[0]
        w=U*U//y
        w2=w*w//U
        w3=w*w2//U
        return logs(x*y,U**2)[0]-GAM+w2//2+w3//6-(w+1)**5//(10*U**4)-1-b+b*ln//(y-U)

    def slope(y,bl,bh):
        l,h=logs(y)
        w=U*U//y
        # derivative w.r.t. log Y, divided by 4
        r=U-w*w//U-w**3//(2*U**2)+w**5//(2*U**4)
        return (r-15-ceil(bh*(y*h-(y-U)*U),(y-U)**2),
                r+15-bl*(y*l-(y-U)*U)//(y-U)**2)

    def model(k,x,xi):
        # Lower the base variance to a gridpoint and the received signal
        # separately. Use an increasing concave minorant in the signal.
        y=U+k*xi//x
        require(y>=18*U//10,'variance floor')
        b=up(k,x)
        bl=dn(k,x)
        if gap2(y,b,1)<=0:
            require(slope(y,bl,b)[0]>0,'slope')
            return (y,b,x,0,0,0,0,0)
        l,h=y,100*y
        for _ in range(34):
            m=(l+h)//2
            if curvature(m,bl)>0:
                l=m
            else:
                h=m
        a=h+h//10**5
        t=y+68*(l-y)//100
        require(t>y and gap2(t,bl,0)>0 and gap2(a,b,1)<0,'join signs',k,x,y,t,a)
        sl,sh=slope(t,bl,b)
        require(sl>0,'line slope')
        f=fvalue(t,x,b)
        # When the inflection point is exceptionally near the base,
        # a downward translation ensures overlap at the join.
        f=min(f,fvalue(a,x,b)-ceil((a-t)*sh,t))
        return y,b,x,a,t,sl,sh,f

    def calc(info,s,derive=False):
        y,b,x,a,t,sl,sh,f=info
        Y=y+s*U//x
        if a:
            v=f+(Y-t)*(sh if Y<t else sl)//t
            if Y>=a:
                v=min(v,fvalue(Y,x,b))
        else:
            v=fvalue(Y,x,b)
        if not derive:
            return 4*v
        # log-s slope for all inputs at least s. Use the line up to
        # switch and the log-convex branch beyond it.
        z=max(a,Y)
        d=slope(z,b-1,b)[0]*(z-y)//z
        if a:
            d=min(d,sl*(Y-y)//t)
        require(d>=0,"log slope")
        return 4*v,4*d

    def alpha_model(x):
        xi=low(shape_line(Q(x,U)))
        cache={}
        rows=[]
        for k in K[:LENGTH]:
            if k not in cache:
                cache[k]=model(k,x,xi)
            rows.append(cache[k])
        return rows

    # Clock average. The same losses work separately at either endpoint.
    LOSS=7*U//1000
    def losses():
        q=Q(1,RAT)
        tail=4*Q(47,100)*RAT*q**(3*LENGTH)*Q(1-q**5,1-q**3)
        require(tail<Q(3,1000),'clock remainder')
        for x,c,h in [(Q(7825,10000),Q(38,100),Q(40,1000)),
                      (Q(9,10),Q(9,5),Q(25,1000))]:
            a=Q(1,x)+c
            z=Q(a,4)
            bound=4*(2*z*z+2*c*z+Q(2,3)*Q(115,100)*a*a)
            require(bound*h*h<8*Q(4,1000),'shape interpolation')
        require(Q(988,1000)**2*Q(7,10)>Q(826,1000)**2 and RAT**4*988<1000,'rates')

    NODES=(7825,8225,8625,9000,9250,9500,9750,10000)

    def summary(rows, factor, deriv=False):
        ss=dd=0
        for k,row,w in zip(K,rows,CLOCK):
            y=dn(k,factor)
            if deriv:
                f,d=calc(row,y,True)
                dd+=weight(d,w)
            else:
                f=calc(row,y)
            ss+=weight(f,w)
        return ss-LOSS,dd

    def top(rows):
        # Contact lower derivative from the common minimum signal at every level.
        w0=d0=0
        for n,row in enumerate(rows):
            s=BETA*47*POWER[2*n+1]//(100*U)-30000
            f,d=calc(row,s,True)
            w0+=weight(f,CLOCK[n])
            d0+=weight(d,CLOCK[n])
        require(w0-LOSS>6*U//100 and d0>=19*U//100,'upward slopes',w0,d0)
        base=sum(weight(calc(row,0),w) for row,w in zip(rows,CLOCK))-LOSS
        require(base>=-65*U//100,'isolated')
        # Top packet with internal neighbors.
        cells=0
        worst=U
        stack=[(BETA**2//U,U),(U,4*U)]
        while stack:
            l,h=stack.pop()
            y=max(l,root(l))
            val,_=summary(rows,y)
            gap=val-ceil(logs(U+up(h,h))[1],2)
            if gap>0:
                worst=min(worst,gap)
                cells+=1
            else:
                require(h-l>=U//1000000,'plateau',l,h,val,gap)
                mid=(l+h)//2
                stack.extend(((l,mid),(mid,h)))
        f,d=summary(rows,4*U,True)
        require(f>ceil(logs(17*U)[1],2) and d>U,'infinite plateau',d)
        return cells,worst,d0

    def layer_range(rows,l,h):
        # The endpoint trials below are covered for every m in [l,h]
        # by scaled_arrays(), including the last multiplication floors.
        weak=strong=dstrong=0
        tx=UPPER[2*h]
        ty=POWER[6*l]
        last=None
        for n,row in enumerate(rows):
            w=CLOCK[n]
            weakarg=BETA*(K[n+h]-30000)//tx
            strongarg=(826*U//1000)*(K[n-l]-30000)*ty//(U*U) if n>=h else 0
            key=(row,weakarg,strongarg)
            if key!=last:
                last=key
                f=calc(row,weakarg)
                if strongarg:
                    e,g=calc(row,strongarg,True)
                else:
                    e=calc(row,0)
                    g=0
            weak+=weight(f,w)
            strong+=weight(e,w)
            dstrong+=weight(g,w)
        return weak-LOSS,strong-LOSS,dstrong

    def check_layers(nodes=NODES):
        require(nodes[0]==7825 and nodes[-1]==10000 and 9000 in nodes and
                all(0<b-a<=(400 if b<=9000 else 250) for a,b in zip(nodes,nodes[1:])),
                'shape grid')
        audit_schedule()
        scaled_arrays()
        losses()
        lines()
        data=[alpha_model(n*U//10000) for n in nodes]
        tops=[top(v) for v in data]
        print('plateau intervals',sum(a for a,b,c in tops),'minimum common-signal derivative d0 (1e-12)',min(c for a,b,c in tops),flush=True)
        worst=U
        stack=[(0,WIDTH-1)]
        count=0
        while stack:
            l,h=stack.pop()
            a,b,c=(min(group) for group in zip(*(layer_range(r,l,h) for r in data)))
            w=dn(a,POWER[3*l])*988//1000
            gap=min(w-2*U//10,w+b-399*U//1000,w+c-U//2)
            if gap>0:
                worst=min(worst,gap)
                count+=1
            else:
                require(h>l,'layer comparison',l,h,a,b,c,w,gap)
                t=(l+h)//2
                stack.extend(((l,t),(t+1,h)))
        require(POWER[3*WIDTH]*6*988>110000*U,'level tail')
        print('level ranges',count,'minimum slack (1e-12)',worst,flush=True)

    def logq(z,upper=False):
        z=Q(z)
        return Q(logs(z.numerator,z.denominator)[int(upper)],U)


    def constants():
        pi_lo=4*sum(Q((-1)**j,(2*j+1)*a**(2*j+1)) for a in (2,3) for j in range(8))
        require(Q(1,4)+225*pi_lo*Q(1,1024)>Q(94,100),'gamma projection')
        require(Q(693,1000)<logq(2)<logq(2,True)<Q(7,10),'log two')
        require(Q(398,1000)<logq(Q(149,100))<logq(Q(149,100),True)<Q(399,1000),'chord')
        a=Q(831,1000)**2
        require((1-Q(3,2)*Q(29,100)**2)**2*(1+a*a)>1,'top curvature')
        require(Q(51,100)>Q(71,100)**2 and 1+Q(14,5)**2<9,'top endpoint')
        require((1+Q(7,10)*Q(14,5))**2<1+Q(14,5)**2,'switch')
        require(Q(143,1000)**2<4*Q(98,1000)*Q(3,10),'moving slope')
        require(Q(999,1000)+Q(3,10)*logq(4)>logq(1+Q(14,5)**2,True)*Q(1,2),'far end')

    def eisenstein_conj(u):
        return u[0] - u[1], -u[1]

    def a4_controls():
        count = 0
        def reject_fn(name, fn, *args):
            nonlocal count
            expect_error(name, fn, *args)
            count += 1
        def false_claim(name, claim):
            reject_fn(name, require, claim, name)
        reject_fn("indefinite input", psd, [[ONE, (2, 0)], [(2, 0), ONE]])
        reject_fn("non-Hermitian", psd, [[ONE, ONE], [O, ONE]])
        reject_fn("shape grid", check_layers, NODES[:1] + NODES[2:])
        reject_fn("shape grid", check_layers, NODES[:3] + NODES[4:])
        reject_fn("polynomial", positive, [1, -2], Q(0), Q(1))
        reject_fn("log domain", logs, 0)
        reject_fn("variance floor", model, U // 10, U, U)
        w = [O, ONE, (0, 1), (-1, -1)]
        tetra = [[add(ONE, emul((2, 0), emul(eisenstein_conj(i), j))) for j in w] for i in w]
        val = eisenstein_sums(tetra)
        require(val == [(72, 0), val[1], (72, 0), O], "tetrahedron orientation")
        false_claim("strict alternating discount", val[2][0] < val[0][0])
        false_claim("swap the two characters", val[2] == val[3])
        false_claim("load threshold rounded up", Q(832, 1000)**2 * RAT**4 <= Q(7, 10))
        false_claim("underpriced singleton", logq(Q(149, 100)) <= Q(398, 1000))
        false_claim("extend quartic shape profile", shape_line(Q(4, 5)) <= 1)
        require(count == 12, "a4 controls")
        return count

    check_log()
    constants()
    alternating()
    kernel()
    spectral()
    check_layers()
    nctrl = a4_controls()
    print("[M3 Alternating A4/V4] spectral 0.70 + nested cuts OK | controls", nctrl)


def verify_dihedral_two_pair():
    need = require
    # A unit is 10^-21. All enclosures are in multiples of that unit.
    S = 10**21


    def up(x, y):
        return -((-x) // y)


    def mul(x, y):
        return x*y//S


    def div(x, y):
        return x*S//y


    def root(x):
        return isqrt(S*x)


    def series(x):
        y = div(x-S, x+S)
        z = mul(y, y)
        a = 0
        for j in range(43, 0, -2):
            a = S//j + mul(a, z)
        return 2*mul(a, y)


    LN = series(2*S)


    def ilog_d8(x):
        need(x >= S, "log range")
        k = 0
        while x >= 2*S:
            k += 1
            x //= 2
        need(k <= 60, "log shifts")
        return series(x) + k*LN


    # I(x) = integral exp(-y)/(1+xy). Use convergents on a dyadic mesh.
    STEP = 4096


    @lru_cache(maxsize=40000)
    def node(n):
        if n == 0:
            return S
        x = n*S//STEP
        need(0 < x < 128*S, "Stieltjes mesh")
        depth = 24 + 220*(1+x//S)
        while True:
            a, b = 0, (depth//2+1)*x
            for j in range(depth, 0, -1):
                p = ((j+1)//2)*x*S
                a, b = p//(S+b), up(p, S+a)
            l, h = S*S//(S+b), up(S*S, S+a)
            if h-l <= 1000:
                return (h+l)//2
            depth *= 2
            need(depth <= 200000, "Stieltjes depth")


    def resolvent(x):
        # Interpolate six consecutive points, t in [0,1].
        m = 1 << max(0, (x//S).bit_length()-1)
        n, t = divmod(x*STEP//m, S)
        y0, y1, y2, y3, y4, y5 = (node((n+i)*m) for i in range(6))
        q = y5 - 5*y4 + 10*y3 - 10*y2 + 5*y1 - y0
        q = y4 - 4*y3 + 6*y2 - 4*y1 + y0 + (t-4*S)*q//(5*S)
        q = y3 - 3*y2 + 3*y1 - y0 + (t-3*S)*q//(4*S)
        q = y2 - 2*y1 + y0 + (t-2*S)*q//(3*S)
        return y0 + mul(t, y1-y0 + (t-S)*q//(2*S))


    # First order enclosures, radii include all rounding errors.
    class Form:
        __slots__ = ('x', 'p', 'q', 'r', 'w', 'e', 'a')

        def __init__(self, x, p=0, q=0, r=0, w=0, e=0):
            self.x, self.p, self.q, self.r, self.w, self.e = x,p,q,r,w,e
            self.a = abs(p)+abs(q)+abs(r)+abs(w)+e

        def __add__(self, b):
            if isinstance(b, int):
                return Form(self.x+b, self.p,self.q,self.r,self.w,self.e)
            return Form(self.x+b.x, self.p+b.p,self.q+b.q,self.r+b.r,
                        self.w+b.w,self.e+b.e)

        __radd__ = __add__

        def __neg__(self):
            return Form(-self.x,-self.p,-self.q,-self.r,-self.w,self.e)

        def __sub__(self, b):
            if isinstance(b,int):
                return self + (-b)
            return Form(self.x-b.x,self.p-b.p,self.q-b.q,self.r-b.r,
                        self.w-b.w,self.e+b.e)

        def __rsub__(self, b):
            return -self + b

        def __mul__(self, b):
            if isinstance(b,int):
                return self.linear(mul(self.x,b),b,1)
            x,y = self.x,b.x
            return Form(x*y//S,(self.p*y+x*b.p)//S,(self.q*y+x*b.q)//S,
                        (self.r*y+x*b.r)//S,(self.w*y+x*b.w)//S,
                        6+(abs(x)*b.e+abs(y)*self.e+self.a*b.a)//S)

        __rmul__ = __mul__

        def linear(self, z, slope, error):
            return Form(z, self.p*slope//S, self.q*slope//S, self.r*slope//S,
                        self.w*slope//S, error+5+abs(slope)*self.e//S)

        def inv(self):
            x = self.x
            if x <= self.a:
                raise Split
            return self.linear(div(S,x),-S**3//(x*x),
                               4+self.a//S+S*S*self.a**2//(x*x*(x-self.a)))

        def fsqrt(self):
            lo = self.x-self.a
            if lo <= 0:
                raise Split
            if self.x<S//4 or self.a>1000*S:
                raise Split
            z = root(self.x)
            return self.linear(z, S*S//(2*z),
                               10000+S*S*self.a**2//(2*z*(z+root(lo))**2))

        def pos(self):
            x,b = self.x,self.a
            if x >= b:
                return self
            if x <= -b:
                return Form(0)
            # Linearization at the center. The secant slope balances both ends.
            return self.linear(max(0,x),div(x+b,2*b),4+b//S+(b*b-x*x)//(2*b))

        def lo(self):
            return self.x-self.a

        def hi(self):
            return self.x+self.a


    class Split(Exception):
        pass


    def flog(t):
        # tangent plus two-sided remainder
        if t.lo() <= 0:
            raise Split
        return t.linear(ilog_d8(t.x), div(S,t.x),
                        10**6+t.a//S+S*t.a**2//(2*t.lo()*t.x))


    def jhat(t):
        if not t:
            return 0, S//2
        if t < S//10:
            val,der = 0,0
            for j in range(24,0,-1):
                val = S//(j+1)-mul(t,val)
                der = (j*S)//(j+1)-mul(t,der)
            return mul(t,val),der
        z = div(ilog_d8(S+t),t)
        return S-z, div(z-div(S,S+t),t)


    def charge(c,y):
        # Upper support of the concave perspective c J(y/c).
        if c.x == 0:
            return c
        t = max(0,div(y.x,c.x))
        j,d = jhat(t)
        e = j-mul(t,d) if t < S//10 else 2*j-S+div(S,S+t)
        return c*e + y*d + 10**10*(2+(c.a+abs(c.x)+y.a+abs(y.x))//S)


    def coeff(x):
        need(0 <= x < 100*S, 'resolvent range')
        i = resolvent(x)
        return mul(x,i), i


    def pair(g,z,kind,lower=True):
        # P(g,z) = E ilog_d8(1+g Y+z Y^2), A(g,z) = integral (g+zy)/(1+gy+zy^2).
        # Compute value and first partials at a nearby point with separated roots.
        t,d = g.x,z.x
        need(t > 0 and d >= -10**5, 'quadrature data')
        discr = t*t-4*S*d
        need(discr >= -10**8*S, 'real roots')
        h = (t+isqrt(max(0,discr)))//2
        l = max(0,t-h)
        h = max(h,l+S//1000)
        t, d = h+l, mul(h,l)
        m = h-l
        need(h < 100*S, "root limit")
        f,i = coeff(h)
        b,j = coeff(l)
        if kind:
            val = (h*f-l*b)//m
            hd,ld = f+S-i-val,b+S-j-val
            a1 = (h*hd+l*ld)*S//(m*m)
            a2 = -(hd+ld)*S*S//(m*m)
            ev = 2*10**7*(h+l)//m + 10
            ed = (2*ev+5*10**7)*S*S//(m*m)+2
            eg = (ev+3*10**7)*(h+l)*S//(m*m)+2
            cap1,cap2 = S,S
        else:
            val = f+b
            a1 = div(j-i,m)
            hl = div(S-i,h)
            if l < S//1000000:
                ll = S-2*l+6*mul(l,l)
                er = 10**6
            else:
                ll = div(S-j,l)
                er = 2+10**5*S//l
            a2 = div(ll-hl,m)
            ev,eg,ed = 3*10**7,2+2*10**5*S//m,4+(er+10**5*S//h+5)*S//m
            cap1,cap2 = S,2*S
        a1,a2 = min(cap1,max(0,a1)),min(cap2,max(0,a2))
        u,v = g-t,z-d
        w = val + u*a1 + v*a2
        err = ev+8+(u.a+abs(u.x))*eg//S+(v.a+abs(v.x))*ed//S
        if not lower:
            return w+err
        x,y = u.a+abs(u.x),v.a+abs(v.x)+1
        # Upper bounds on the quadratic remainder from the two positive integrals.
        p,q = t-x,d-y
        def rem(n):
            e = n*x+n*(n+1)*y
            if p > 0:
                e = min(e, (x+n*y)*S//p)
                if q > 0:
                    e = min(e,max(div(x,p),div(y,q)))
            return e+1
        n = 1 if kind else 2
        m1 = mul(x,min(cap1,a1+eg))+1
        m2 = mul(y,min(cap2,a2+ed))+1
        return w-err-1-(m1*rem(n)+m2*rem(n+1))//(S if kind else 2*S)


    def cost_poly(s):
        # Taylor expansion of b^(-2/3), with b >= 1.
        x = s*s
        b = S+2*S*x
        p = icbrt(b.x*S*S)
        # z=b^(-2/3)
        y = b.linear(S**3//(p*p), -2*S**4//(3*p*p*b.x),
                     30+5*b.a*b.a//(9*S))
        return flog(S+x*x*y)*(S//2)


    def icbrt(n):
        r = 1 << up(n.bit_length(),3)
        while True:
            t = (2*r+n//(r*r))//3
            if t >= r:
                return r
            r = t


    def small(s,k,L,G,price):
        x = G*L.inv()-S
        if x.x <= 0:
            raise Split
        w = (S+x).inv()
        z = w*w
        phi = flog(S+x)-5773*S//10000+z*(S//2+w*(S//6-z*(S//10)))
        # charge via a supporting plane
        return (2*S)*phi+2*S*flog(L)-LN-k*charge(L,G-L)-price-10**8


    def trial(s,d,k,a,price,r,omega):
        c = (S-d*d).fsqrt()
        L = c+d
        N = L+k
        end = a-d*(S+2*S*a*L)
        if end.hi() < 0:
            return True
        if d.x >= S*38//100:
            raise Split
        scale = s.inv()
        H = s*(S+(s-2*S*d).pos()*(s-2*S*d).pos()*(S//10))
        K = k*H
        center = N+K
        g2 = center*center+182*S//100*N*r
        if 18*N.x*r.x > 100*K.x*K.x:
            g2 = N*(N+2*S*(K+r))
        if g2.lo() > 0 and small(s,k,L,g2.fsqrt(),price).lo() >= 0:
            return True
        ratio = (S+67*S//100*s*s)*d*scale*scale
        invb = S+ratio*(H-d)*(S-ratio*H).inv()
        t = K+r
        V = k*d+r*invb
        v = omega*(t-(t-V).pos())
        u = t-v
        if u.x*4 < t.x and (u.x-v.x)**2 > K.x**2:
            g2 = N*(N+2*S*t)+(u-v)*(u-v)
            if g2.lo()>0 and small(s,k,L,g2.fsqrt(),price).lo() >= 0:
                return True
        ca = c*c*k
        db = d*d*k
        A = c+ca+u
        B = d+db+v
        aa = 2*S*a
        bb = 2*S*d*(S+aa*c)*(S-2*S*d*d).inv()
        gain = pair(aa*(center+r),a*a*g2,False)
        det = (c+ca)*B+u*(d+db)
        reduced = pair(aa*A+bb*B,aa*bb*det,True)
        full = pair(aa*(center+r),aa*aa*A*B,True,False)
        nor = S+aa*c+bb*d+aa*a
        combined = gain + reduced - full-flog(nor)-price
        combined = combined-k*(charge(c,ca+u)+charge(d,db+v))
        return combined.lo() > 0


    def base(s,d,k,a,price):
        c = (S-d*d).fsqrt()
        L = c+d
        g = L+k*(S+s)
        if small(s,k,L,g,price).lo() >= 0:
            return 1
        aa = 2*S*a
        t = d*(S+aa*L)-a
        if t.hi() < 0:
            return -1
        norm = S+aa*L+aa*a
        x = a*g
        if x.x <= 0:
            raise Split
        f,i = coeff(x.x)
        grad = div(S-i,x.x)
        loggain = x.linear(f,grad, 2*10**7+10**5*x.a//x.x+2*x.a//S +
                            min(x.a*x.a//S,S*x.a*x.a//(2*max(1,x.lo())**2)))
        v = 2*S*loggain-flog(norm)-price-k*charge(L,g-L)
        if v.lo() < 0:
            return 0
        return 1 if t.lo() >= 0 else -1


    def weight(s):
        if s.x < S//2:
            return s*(35*S//100+5*S//2*s)
        if s.x < 3*S//4:
            return s*(8*S//5)
        if s.x < 85*S//100:
            return 5*S*s-255*S//100
        return Form(17*S//10)


    def var(iv,i):
        a,b = iv
        return Form((a+b)//2, *([0]*i+[up(b-a,2)]))


    def cover(box,check,weights,depth=0):
        try:
            if check(box):
                return 1
        except Split:
            pass
        i = max(range(len(box)),key=lambda j: (box[j][1]-box[j][0])*weights[j])
        a,b = box[i]
        m = (a+b)//2
        need(depth<100 and a<m<b, ('box failed',box))
        return sum(cover(box[:i]+(sub,)+box[i+1:],check,weights,depth+1)
                   for sub in ((a,m),(m,b)))


    def basic(box):
        s,d = var(box[0],0),var(box[1],1)
        k = weight(s)
        a = k*(S+s)*(S//2)
        price = cost_poly(s)
        res = base(s,d,k,a,price)
        return res != 0


    def four(box):
        s,d,r,w = (var(x,i) for i,x in enumerate(box))
        k = weight(s)
        a = k*(S+s)*(S//2)
        price = cost_poly(s)
        return trial(s,d,k,a,price,r,w)


    def large(box):
        s,L = var(box[0],0),var(box[1],1)
        k = Form(17*S//10)
        if s.x < S:
            cost = cost_poly(s)
        else:
            cost = flog(S+s*s*(481*S//1000))*(S//2)
        return small(s,k,L,L+k*(S+s),cost).lo() > 0


    def tail_box(box):
        s,L = var(box[0],0),var(box[1],1)
        k = weight(s)
        g = ((L+k)*(L+k+2*S*(s*k+2*S))).fsqrt()
        return small(s,k,L,g,cost_poly(s)).lo() > 0


    def sweep():
        counts = [0,0,0,0]
        ends = [10,12,15,20,30,40,50,60,75,85,86]
        for i,h in zip(ends,ends[1:]):
            rad = (i*S//100,h*S//100)
            counts[0] += cover((rad,(S,1415*S//1000)),tail_box,(3,1))
            counts[1] += cover((rad,(0,708*S//1000)),basic,(2,1))
            for l,j in [(0,10),(10,50),(50,100),(100,200)]:
                b = (rad,(0,35*S//100),(l*S//100,j*S//100),(0,S))
                factors = (36,40,6,1+j//24) if i<30 else (20,16,4,2+j//42)
                counts[2] += cover(b,four,factors)
        for i,h in [(86,100),(100,200),(200,400),(400,800),(800,1400)]:
            counts[3] += cover(((i*S//100,h*S//100),(S,1415*S//1000)),large,(1,1))
        return counts


    # Small polynomial identities and the noncompact portions of the proof.
    def bernstein(coeff, l, h, name):
        n = len(coeff)-1
        for m in range(n+1):
            b = sum(coeff[i]*comb(i,v)*l**(i-v)*h**v*comb(n-i,m-v)
                    for i in range(n+1)
                    for v in range(max(0,m+i-n),min(i,m)+1))
            need(b > 0, name)


    def interpolate(function,n):
        # Recover the polynomial from n+1 forward differences.
        c = [Q(0)]*(n+1)
        base = [Q(1)]
        y = [function(Q(i)) for i in range(n+1)]
        for i in range(n+1):
            for j,a in enumerate(base):
                c[j] += a*y[0]*Q(1,factorial(i))
            base = [a-i*b for a,b in zip([0]+base,base+[0])]
            y = [b-a for a,b in zip(y,y[1:])]
        return c


    def geom(s,loss=Q(9,100)):
        a = 1+s*s*Q(1,10)
        g = 1+Q(67,100)*s*s
        return loss*(1+2*s)*(Q(85,6)*s-g*a)-2*s*s*a*a*g


    def cold_test(u):
        need(0 < u <= Q(1,10), 'cold radius')
        need((1-Q(1415,1000)*u)*(1-u*u)*Q(118,100)>1,'density')
        need((1+2*u*u+u+Q(2,1000))*Q(89,100)<1,'cold derivative')
        need(48**3*100>47**3*102, 'cold normalization')
        need(Q(39,100)*Q(47,10)>Q(118,100)+Q(1,2),'cold comparison')
        need((1+2*u*u+u+Q(6,10))*Q(17,100)<Q(3,10),'cold plateau')
        need(Q(17,100)>Q(1415,1000)*u+Q(39,100000),'cold reserve')


    def constants():
        q = Q
        cold_test(q(1,10))
        need(q('1.31')**6>5 and q('1.02')**6>1+4*q('.131')**2,'edge cutoff')
        need(q('.102')+q('.1')+q('.0025')<q(10,48),'two clipped factors')
        need(q('.102')-q(1,80)>q('8.5')*q('.102')**2,'one clipped factor')
        need(q(85,6)**3>3*(1+q(238,27))**3,'large geometry')
        need(3*q('.481')**3*3>1,'cube root rounding')
        need((1+q('.074'))**6<1+q(2)*q('.74')*(1+2*q('.74'))**(-1),'enhanced edge')
        need(q('.6')*(1+q('.67')*q('.74'))*(1+q('.074'))<1,'beta numerator')
        l,h = q(1,10),q(86,100)
        bernstein(interpolate(geom,8),l,h,'geometric budget')
        bernstein(interpolate(lambda s: q(2,3)*20*s-
                              (1+s*s*q(1,10))*(1+q('.67')*s*s)*(1+q('1.6')*s),5),
                  l,h,'clipped sender')
        # d/s on the branch requiring correction.
        for i,j,k in [(10,50,lambda s:q('.35')+q('2.5')*s),
                      (50,75,lambda s:q('1.6')),(75,86,lambda s:q(2))]:
            bernstein(interpolate(lambda s:q(6,5)*(1+k(s)*s*(1+s))-k(s)*(1+s),3),
                      q(i,100),q(j,100),'shape cutoff')
        need(q('.35')*(1+2*q('1.285')*q('1.59'))>q('1.59'),'weak axis cutoff')
        need(q('1.415')**2>2 and q('.708')**2>q(1,2),'sqrt cover')
        need(resolvent(2*S)+10**5 < 48*S//100,'first slope')
        need(resolvent(37*S//10)+10**5 < 39*S//100,'second slope')
        need(2+q(2,3)*q('1.7')*q('1.415')<4,'slope check')
        need(sum(q(1,i) for i in range(1,33))-q(ilog_d8(65*S//2),S)
             < q(5773,10000),'Euler constant')
        need(16-48*q('3.115')*(14*q('1.7'))**(-1)>q('9.6'),'tail slope')
        x = q('9.6')*q('3.115')*q('1.7')*q(1,2)
        y = q('.481')+q(1,196)
        need(ilog_d8(int(x*S))+ilog_d8(int(S*y**(-1)))//2 >
             2*5773*S//10000 + (17*1415)*S//10000,'large tail')
        # Narrow-band weak-axis deficit example: c=1599/1601, d=80/1601, a=3/5, b=281584/2550401.
        c0,d0,a0 = q(1599,1601),q(80,1601),q(3,5)
        need(c0*c0+d0*d0==1,'narrow band unit')
        b0 = d0*(1+2*a0*c0)*(1-2*d0*d0)**(-1)
        need(b0==q(281584,2550401) and 0<b0<a0,'narrow band exact b')
        need(d0*(1+2*a0*(c0+d0))<a0 and d0*(1+2*a0*c0+2*b0*d0)==b0,'narrow band deficit sign')

    def reject_label(label, action):
        try:
            action()
        except RuntimeError as err:
            need(err.args == (label,), "wrong rejection")
            return 1
        raise RuntimeError("accepted mutation " + label)

    def d8_controls():
        count = 0
        def bad(label, claim):
            return reject_label(label, lambda: need(claim, label))
        count += reject_label("geometric loss", lambda: bernstein(
            interpolate(lambda s: geom(s, Q(1, 25)), 8), Q(1, 10), Q(86, 100), "geometric loss"))
        count += reject_label("wrong chord", lambda: bernstein([1, -5, 5], Q(0), Q(1), "wrong chord"))
        count += bad("too small gamma", sum(Q(1, j) for j in range(1, 33)) -
                     Q(ilog_d8(65 * S // 2), S) < Q(57, 100))
        count += bad("mesh slope", resolvent(2 * S) < S // 3)
        count += bad("wrong cut factor", Q(1, 2) * Q(48, 10) - Q(118, 100) >= Q(3, 2))
        count += reject_label("root inflation", lambda: need(
            small(Form(S), Form(17 * S // 10), Form(S), Form(44 * S // 10), Form(S // 4)).lo() > 0,
            "root inflation"))
        count += bad("wrong overlap denominator", 1 + Q(1, 2)**2 >= Q(4, 3))
        count += reject_label("log range", lambda: ilog_d8(S // 2))
        count += reject_label("Stieltjes mesh", lambda: node(128 * STEP))
        count += reject_label("cold radius", lambda: cold_test(Q(11, 100)))
        need(count == 10, "d8 control count")
        return count

    constants()
    nctrl = d8_controls()
    counts = sweep()
    print("[M4 Dihedral D8] interval counts (tail, base, corrected, large):", *counts, "| controls", nctrl)


def main():
    counts = syntax_audit()
    print("AST", "/".join(map(str, counts)))
    verify_master_assembly()
    verify_quintic_fifth_norm()
    verify_alternating_quartic()
    verify_dihedral_two_pair()
    print("PASS")


if __name__ == "__main__":
    main()
