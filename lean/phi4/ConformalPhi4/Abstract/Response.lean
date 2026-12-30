import ConformalPhi4.Abstract.Scalar
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

open Budget Finset
variable {K s r L R E B z : ℝ} {i n m : ℕ} {c b e v : ℕ → ℝ}

namespace Budget
variable (p : Budget K s r)
include p

def joinedCost (K s r : ℝ) := weight K r + (K + weight K r * K) * amp K s r / (1-s)
lemma j1 : 1 ≤ joinedCost K s r :=
  p.w1.trans (le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (add_nonneg p.kn (mul_nonneg (zero_le_one.trans p.w1) p.kn)) p.an)
    (sub_nonneg.mpr p.sl.le)))

theorem joined (j : Joined K s r i n E B z) :
    |z| ≤ joinedCost K s r * (E + s^i * B) := by
  obtain ⟨c,b,e,h,hc,hi,he,hb,h₀,hz⟩ := j
  let D := weight K r
  let A := (K + D*K) * amp K s r / (1-s)
  have hD : 1 ≤ D := p.w1
  have hd := zero_le_one.trans hD
  have hB := (h.nonneg 0).trans hb
  have hE := (h.even_nonneg 0).trans h₀
  have hk := p.kn
  have hs := p.pos
  have ha := p.an
  have hsl := sub_pos.mpr p.sl
  have hA : 0 ≤ A := by unfold A; positivity
  have eq : D * (1-r) = K := div_mul_cancel₀ _ (sub_pos.mpr p.lt).ne'
  have eq' : A * (1-s) = (K+D*K) * amp K s r := div_mul_cancel₀ _ hsl.ne'
  have aux (k : ℕ) : |c k| + D*e k ≤ D*E + A * s^i * B * (1-s^k) := by
    induction k with
    | zero => simpa [hc] using mul_le_mul_of_nonneg_left h₀ hd
    | succ k ih =>
      have H := p.growth h.toScalarStep zero_le_one le_rfl (by simpa [hc] using hb :
        |c 0| + b 0 ≤ B) k
      have tri : |c (k+1)| ≤ |c (k+1) - c k| + |c k| := by
        simpa using abs_add_le (c (k+1) - c k) (c k)
      have H₁ := hi k
      have H₂ := mul_le_mul_of_nonneg_left (he k) hd
      rw [pow_add] at H₁ H₂
      rw [pow_succ]
      linarith only [H₁,H₂,ih,tri,congrArg (· * e k) eq,congrArg (· * (s^i * B * s^k)) eq',
        mul_le_mul_of_nonneg_left H (show 0 ≤ (K+D*K)*s^i*s^k by positivity)]
  have tri : |z| ≤ |z-c n| + |c n| := by simpa using abs_add_le (z-c n) (c n)
  change |z| ≤ (D+A)*(E+s^i*B)
  linarith only [tri,hz,aux n,le_mul_of_one_le_left (h.even_nonneg n) hD,
    show 0 ≤ A*s^i*B*s^n by positivity, mul_nonneg hA hE, show 0 ≤ D*s^i*B by positivity]

def size (K s r : ℝ) := 1 + amp K s r + fast K s r + evenAmp K s r +
  (K * evenAmp K s r + inc K s r)

lemma sz : 1 ≤ size K s r := by
  unfold size
  linarith [p.an,p.fn,p.en,p.ic,mul_nonneg p.kn p.en]

lemma source_bounds (h : Source K s r c b e) (h₀ : |c 0| + b 0 ≤ K) (k : ℕ) :
    let M := size K s r * K
    |c k| ≤ M ∧ b k ≤ M * r^k ∧ e k ≤ M * (r^k)^2 ∧
      |c (k+1) - c k| ≤ M * (r^k)^2 := by
  have hk := p.kn
  have hr := p.rp
  obtain ⟨he,hi⟩ := p.parity h h₀ k
  rw [mul_pow,← sq] at he hi
  have H := (le_add_of_nonneg_right (h.nonneg k)).trans
    (p.growth h.toScalarStep zero_le_one le_rfl h₀ k)
  have F := p.remainder h.toScalarStep zero_le_one le_rfl h₀ k
  refine ⟨H.trans ?_,F.trans ?_,he.trans ?_,hi.trans ?_⟩ <;>
    gcongr <;> unfold size <;> linarith [p.an,p.fn,p.en,p.ic,mul_nonneg p.kn p.en]

end Budget

def responseRate (odd : Bool) (r : ℝ) := if odd then r else r*r

namespace PairRun
variable {odd : Bool} {response : ℝ}
  (P : PairRun K s r L R odd m c b e v response) (p : Budget K s r)
  (h : Source K s r c b e) (h₀ : |c 0| + b 0 ≤ K) (hv : ∀ k, 0 ≤ v k)

def fee (K s r : ℝ) := 10 * joinedCost K s r * K * (size K s r * K)
include p
lemma fee_lower : 2 * joinedCost K s r * K ≤ fee K s r ∧
    K * (size K s r * K) ≤ fee K s r := by
  have hk := p.kn
  have hj := p.j1
  have hm : 1 ≤ size K s r * K := one_le_mul_of_one_le_of_one_le p.sz p.K1
  have h1 := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hj) hk) hm
  have h2 := le_mul_of_one_le_left (mul_nonneg hk (zero_le_one.trans hm)) hj
  unfold fee
  constructor <;> linarith [mul_nonneg hk (zero_le_one.trans hm)]

include P hv h h₀
lemma new_join (k : ℕ) (hk : k < m) :
    |P.u k - P.u (k+1)| ≤ fee K s r * (v k * reach L R k * responseRate odd r ^ k) := by
  let M := size K s r * K
  let w := K * v k * reach L R k
  let a := |c (k+1) - c k| + e k + s^k * b k + (s^k)^2 * |c k|
  let y := b k + s^k * |c k|
  have hs := p.pos
  have hr := p.rp
  have hK := p.kn
  have hM : 0 ≤ M := mul_nonneg (zero_le_one.trans p.sz) hK
  have hw : 0 ≤ w := by have := hv k; unfold w reach; positivity
  have hsr := pow_le_pow_left₀ hs.le p.gap.le k
  have hrr : r^k ≤ 1 := pow_le_one₀ hr.le p.lt.le
  have hs' : s^(k+1) ≤ r^k := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) p.sl.le).trans hsr
  obtain ⟨hc,hb,he,hi⟩ := p.source_bounds h h₀ k
  have hb' := h.nonneg k
  have ha : a ≤ 4*M*(r^k)^2 := by
    have h1 : s^k*b k ≤ r^k*(M*r^k) := by gcongr
    have h2 : (s^k)^2*|c k| ≤ (r^k)^2*M := by gcongr
    unfold a
    change e k ≤ M*(r^k)^2 at he
    change |c (k+1)-c k| ≤ M*(r^k)^2 at hi
    linarith
  have hy : y ≤ 2*M*r^k := by
    have h1 : s^k*|c k| ≤ r^k*M := by gcongr
    change b k ≤ M*r^k at hb
    unfold y
    linarith
  have hd : (r^k)^2 ≤ r^k := by rw [sq]; exact mul_le_of_le_one_right (by positivity) hrr
  have ha' := ha.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hxy : a+y ≤ 6*M*r^k := by linarith
  have hxy' : 0 ≤ a+y := by
    have := h.even_nonneg k
    unfold a y
    positivity
  have join : Joined K s r (k+1) (m-(k+1)) (w * (if odd then y else a))
      (w * (a+y)) (P.u k - P.u (k+1)) := P.local_join k hk
  refine (p.joined join).trans ?_
  have hj := zero_le_one.trans p.j1
  have H : (if odd then y else a) + s^(k+1)*(a+y) ≤ 10*M*responseRate odd r ^ k := by
    have hc' := mul_le_mul hs' hxy hxy' (show 0 ≤ r^k by positivity)
    cases odd
    · simp only [Bool.false_eq_true,if_false,responseRate,mul_pow]; linarith
    · simp only [if_true,responseRate]
      linarith [mul_le_mul_of_nonneg_left hd hM,mul_nonneg hM (pow_nonneg hr.le k)]
  refine le_trans (mul_le_mul_of_nonneg_left (show w * (if odd then y else a) +
    s^(k+1) * (w * (a+y)) ≤ w * (10*M*responseRate odd r ^ k) by
      linarith only [mul_le_mul_of_nonneg_left H hw]) hj) ?_
  unfold w M fee
  exact le_of_eq (by ring)

theorem response_bound :
    |response| ≤ K * (fee K s r + fee K s r) *
      ∑ i ∈ range (m+1), v i * reach L R i * responseRate odd r ^ i := by
  let f := fun i => v i * reach L R i * responseRate odd r ^ i
  let C := fee K s r
  have hK := p.kn
  have hr := p.rp
  have hj := zero_le_one.trans p.j1
  have hM := zero_le_one.trans p.sz
  have hC : 0 ≤ C := by unfold C fee; positivity
  have fn (k : ℕ) : 0 ≤ f k := by
    have := hv k
    unfold f reach responseRate
    split <;> positivity
  have hu : |P.u m| ≤ C * f m := by
    have H : (r^m)^2 ≤ responseRate odd r ^ m := by
      cases odd
      · simp [responseRate,mul_pow,sq]
      · simp only [responseRate,if_true,sq]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le p.lt.le)
    refine (P.terminal).trans ?_
    have := hv m
    have hR : 0 ≤ reach L R m := by unfold reach; positivity
    calc
      _ ≤ K * v m * reach L R m * (size K s r * K * responseRate odd r ^ m) :=
        mul_le_mul_of_nonneg_left ((p.source_bounds h h₀ m).2.2.1.trans
          (mul_le_mul_of_nonneg_left H (by positivity))) (by positivity)
      _ = K * (size K s r * K) * f m := by unfold f; ring
      _ ≤ C * f m := mul_le_mul_of_nonneg_right (fee_lower p).2 (fn m)
  have hsum : |P.u 0| ≤ C * ∑ k ∈ range (m+1), f k := by
    rw [sum_range_succ,mul_add,Finset.mul_sum]
    have ht : |P.u 0 - P.u m| ≤ ∑ k ∈ range m, C * f k := by
      rw [← Finset.sum_range_sub' P.u m]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk =>
        P.new_join p h h₀ hv k (mem_range.mp hk))
    have H := abs_add_le (P.u 0 - P.u m) (P.u m)
    rw [sub_add_cancel] at H
    exact H.trans (add_le_add ht hu)
  have hshift := p.joined P.shift
  rw [pow_zero,one_mul] at hshift
  have h0 : |P.denom*response - P.u 0| ≤ C * ∑ k ∈ range (m+1), f k := by
    have H : f 0 ≤ ∑ k ∈ range (m+1), f k :=
      single_le_sum (fun i _ => fn i) (by simp)
    refine hshift.trans (le_trans ?_ (mul_le_mul_of_nonneg_left H hC))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (fee_lower p).1 (fn 0))
    simp only [f,pow_zero]; exact le_of_eq (by ring)
  have H := abs_add_le (P.denom*response - P.u 0) (P.u 0)
  rw [sub_add_cancel,abs_mul] at H
  refine (le_mul_of_one_le_left (abs_nonneg response) P.lower).trans ?_
  change K * |P.denom| * |response| ≤ K * (C+C) * ∑ k ∈ range (m+1), f k
  linarith only [mul_le_mul_of_nonneg_left (H.trans (add_le_add h0 hsum)) hK]
end PairRun
end ConformalPhi4.Abstract
