"""Check Wick scaling, reflection matrices, and the fractional lattice resolvent."""
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import product
import numpy as np
import mpmath as mp
from scipy.special import gammaincc, roots_hermitenorm
from scipy.integrate import quad
from scipy.linalg import cholesky

def hermite_grid(order, dim):
    x, w = roots_hermitenorm(order)
    ix = np.array(list(product(range(order), repeat=dim)))
    return x[ix], (w[ix] / np.sqrt(2*np.pi)).prod(axis=1)

def wick(x, v):
    return np.stack([x*x-v, x**4 - 6*v*x*x + 3*v*v], axis=-1)

def plane(L, eps):
    # Compute the whole four-column map, including mixing with the constant.
    # Extra digits avoid catastrophic cancellation for L=65537.
    mp.mp.dps = 60
    eps = mp.mpf(str(eps))
    delta = (3-eps)/4
    dm = 3-2*delta
    xg,wg = mp.gauss_quadrature(6, 'hermite')
    nodes = [(x*mp.sqrt(2), w/mp.sqrt(mp.pi)) for x,w in zip(xg,wg)]
    p = L**(-delta)
    q = p/L
    def jets(x,y):
        return mp.matrix([[1, x**2-1, x**4-6*x*x+3, x*y]])
    basis,values = mp.matrix(4,4),mp.matrix(4,4)
    for i,(x,y) in enumerate(((0,0),(1,0),(2,0),(1,1))):
        basis[i,:] = jets(x,y)
        avg = mp.matrix(1,4)
        for (u,w),(v,t) in product(nodes,repeat=2):
            avg += w*t*jets(x*p+mp.sqrt(1-p*p)*u,y*q+mp.sqrt(1-q*q)*v)
        values[i,:] = L**2*avg
    mapping = basis**-1 * values
    exact = mp.diag([L**2,L**(2-2*delta), L**(2-4*delta), L**(1-2*delta)])
    err = mp.mnorm(mapping-exact,mp.inf)
    assert err < mp.mpf('1e-45')
    print(f"L={L} eps={eps} jet max row sum error={float(err):.3e}")
    print("  phi2,phi4,phi*dphi =", " ".join(mp.nstr(mapping[i,i],13) for i in range(1,4)))
    # Constant-background mass projection on 1 < |t| < K, a=1
    K = 3
    def defect(c):
        return (basis**-1 * (values[:,1]*c*(2*(K-1))))[1]
    d = mp.mpf("1e-5")
    derivative = (defect(d)-defect(-d))/(2*d)
    assert abs(derivative-2*(K-1)*exact[1,1]) < mp.mpf("1e-45")
    print("  strip mass derivative =",mp.nstr(derivative,13))
    # The intercept of the bare recursion cancels for any a2 and a3.
    g,a2,a3 = mp.mpf('.001'),5,2
    def uv(mu):
        return mp.matrix([L**eps*g-L**(2*eps)*a2*g*g,
                          L**dm*mu-L**(2*eps)*a3*g*g])
    jac = (uv(d)-uv(-d))/(2*d)
    assert jac[0]==0 and abs(jac[1]-L**dm)<mp.mpf("1e-45")
    print("  d(g',mu')/dmu = (0,",mp.nstr(jac[1],13),")")

def corridor(order, c_values=(0., .08, -.08)):
    # Three times per half. The underlying field is spatially Gaussian-smeared,
    # with the covariance divided by C(0). No time smearing at this stage.
    delta, sigma = .74, .60
    times = np.array([.5, 1.5, 2.5])
    def cov(t):
        r = (t/(2*sigma))**2
        return np.exp(r)*gammaincc(1-delta, r)
    A = cov(times[:,None]-times[None,:])
    B = cov(times[:,None]+times[None,:])
    assert np.linalg.eigvalsh(B)[0] > 0
    full = np.block([[A,B],[B,A]])
    chol = cholesky(A,lower=True)
    z,w = hermite_grid(order, 3)
    half = z @ chol.T
    P = np.linalg.inv(full) - np.kron(np.eye(2), np.linalg.inv(A))
    diag = -.5*np.einsum('ij,ij->i',half @ P[:3,:3],half)
    cross = -half @ P[:3,3:]
    # Density wrt independent halves. Normalizing constant cancels.
    sm = np.array([.25,.5,.25])
    t = half @ sm
    v = sm @ A @ sm
    q,r = wick(t,v).T
    probes = np.array([[0.,0.,0.], [1.,0.,0.], [-1.,0.,0.],
                       [.2,1.5,.1], [.4,-.2,1.7]])
    F = np.exp(1j*(half @ probes.T))
    # Integrate the full six-dimensional reflected density directly.
    # A slab limits peak memory, no positive-square factorization is used.
    pieces = []
    for c in c_values:
        V = .012*r+(.002+c)*q
        W = (w * np.exp(diag-V))[:,None]*F
        pieces.extend([W,-q[:,None]*W])
    # A real source on both outer blocks. The response is the difference
    # of the two normalized integrated Wick-square expectations.
    tilt = w*np.exp(diag-.012*r-.002*q)
    base = np.column_stack([tilt,tilt*np.exp(.6*t)])
    T = np.column_stack(pieces + [base])
    J = np.empty_like(T)
    for start in range(0,len(z),100):
        sl = slice(start,start+100)
        J[sl] = np.exp(cross[sl] @ half.T) @ T
    score = 2*((q[:,None]*base)*J[:,-2:]).sum(axis=0)/(base*J[:,-2:]).sum(axis=0)
    response = (score[1]-score[0]).real
    assert response>0
    print(f"  n={order:2d} -d log Laplace/dc at zero = {response:.12g}")
    out = []
    for i,c in enumerate(c_values):
        j = 2*i*F.shape[1]
        sl = slice(j,j+F.shape[1])
        dsl = slice(sl.stop,sl.stop+F.shape[1])
        M = T[:,sl].conj().T @ J[:,sl]
        dM = T[:,dsl].conj().T @ J[:,sl] + T[:,sl].conj().T @ J[:,dsl]
        dM = (dM - M*(dM[0,0]/M[0,0]))/M[0,0]
        M /= M[0,0]
        err = np.max(np.abs(M-M.T.conj()))
        eig = np.linalg.eigvalsh((M+M.conj().T)/2)
        print(f"  n={order:2d} c={c:+.6f} HermErr={err:.1e} eig=",
              " ".join(f"{u:.10g}" for u in eig))
        assert err < 1e-11 and eig.min() > 0
        out.append((M,dM))
    return out, response

def lattice():
    # Integrate the periodized resolvent before the positive length split.
    a,s = 4.,.76
    for theta in [.011,.14,.7,.88]:
        lam = 4*a*a*np.sin(theta/2)**2
        def integrand(r):
            if r==0: return 0.
            return ((2*a*np.sinh(r/2))**(-2*s)*np.sinh(r)
                    / (2*np.sinh(r/2)**2 + 2*np.sin(theta/2)**2))
        val = sum(quad(integrand,u,v,epsabs=2e-12,epsrel=2e-12)[0]
                  for u,v in [(0,theta),(theta,1.),(1.,55.)])
        val *= np.sin(np.pi*s)/np.pi
        err = abs(val*lam**s-1)
        print(f"  theta={theta:.3f} Stieltjes rel.err={err:.3e}")
        assert err < 2e-10
    # Discrete preimage of an even trigonometric polynomial, range <= k.
    n = 41
    p = 2*np.pi*np.fft.fftfreq(n)
    lam = 2*sum(1-np.cos(t) for t in np.ix_(p,p,p))
    dist = sum(abs(t) for t in np.ix_(*(np.arange(-20,21),)*3))
    for k in [2,5,8]:
        symbol = np.cos(k*np.arccos(1-lam/(2*a*a)))
        kernel = np.fft.fftshift(np.fft.ifftn(symbol))
        err = abs(kernel[dist>k]).max()
        print(f"  k={k} outside l1 radius max={err:.3e}")
        assert err < 1e-12

if __name__ == "__main__":
    print("Wick jets and transverse derivatives")
    for L in (5,17,65537):
        plane(L,.04)
    print("Corridor reflected matrix (normalized)")
    a, ar = corridor(10)
    h=1e-5
    b, br = corridor(14,(0.,.08,-.08,h,-h))
    assert abs(ar-br)<1e-6
    drift = max(abs(i[0]-j[0]).max() for i,j in zip(a,b))
    print(f"  max entry drift 10->14={drift:.3e}")
    err = np.max(abs((b[3][0]-b[4][0])/(2*h)-b[0][1]))
    print(f"  max derivative error={err:.3e}")
    assert err < 1e-8
    print("  c=0 matrix real part")
    print(np.array2string(b[0][0].real,precision=9))
    print("  c=0 max imaginary part",abs(b[0][0].imag).max())
    lattice()
