import ConformalPhi4.Abstract.Basic
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

variable {K s r δ B : ℝ} {c b e : ℕ → ℝ}

/-- All constants are chosen before the initial data. -/
structure Budget (K s r : ℝ) : Prop where
  K1 : 1 ≤ K
  pos : 0 < s
  gap : s < r
  lt : r < 1

namespace Budget
variable (p : Budget K s r)
include p
lemma kn : 0 ≤ K := zero_le_one.trans p.K1
lemma rp : 0 < r := p.pos.trans p.gap
lemma sl : s < 1 := p.gap.trans p.lt

def weight (K r : ℝ) := K / (1-r)
def amp (K s r : ℝ) :=
  weight K r * Real.exp ((K + weight K r * K) / (1-s))
def fast (K s r : ℝ) := 1 + K * amp K s r / (r-s)
def inc (K s r : ℝ) := K * (fast K s r + amp K s r)
def evenAmp (K s r : ℝ) := 1 + inc K s r / (r*r-r*s)

lemma w1 : 1 ≤ weight K r := by
  rw [weight, le_div_iff₀ (sub_pos.mpr p.lt)]
  linarith [p.rp,p.K1]
lemma an : 0 ≤ amp K s r := mul_nonneg (zero_le_one.trans p.w1) (Real.exp_pos _).le
lemma fn : 0 ≤ fast K s r := add_nonneg zero_le_one
  (div_nonneg (mul_nonneg p.kn p.an) (sub_nonneg.mpr p.gap.le))
lemma ic : 0 ≤ inc K s r := mul_nonneg p.kn (add_nonneg p.fn p.an)
lemma eg : 0 < r*r-r*s := sub_pos.mpr (mul_lt_mul_of_pos_left p.gap p.rp)
lemma en : 0 ≤ evenAmp K s r := add_nonneg zero_le_one (div_nonneg p.ic p.eg.le)

theorem growth (h : ScalarStep K s r δ c b) (_hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (h₀ : |c 0| + b 0 ≤ B) (n : ℕ) : |c n| + b n ≤ amp K s r * B := by
  let D := weight K r
  let A := K + D*K
  have hD : 1 ≤ D := p.w1
  have hd : 0 ≤ D := zero_le_one.trans hD
  have hk := p.kn
  have hs := p.pos
  have hB := (add_nonneg (abs_nonneg _) (h.nonneg 0)).trans h₀
  have hA : 0 ≤ A := by unfold A; positivity
  have hDr : D * (1-r) = K := div_mul_cancel₀ _ (sub_pos.mpr p.lt).ne'
  have stage (i : ℕ) : |c i| + D*b i ≤ D*B * Real.exp (A * (1-s^i) / (1-s)) := by
    induction i with
    | zero =>
      simp only [pow_zero, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left h₀ hd, mul_le_mul_of_nonneg_right hD (abs_nonneg (c 0))]
    | succ i ih =>
      have bi := h.nonneg i
      have h1 := (h.increment i).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hk hδ') (by positivity))
      have h2 := mul_le_mul_of_nonneg_left (h.contract i) hd
      have h3 : |c (i+1)| ≤ |c (i+1) - c i| + |c i| := by
        simpa using abs_add_le (c (i+1) - c i) (c i)
      calc
        _ ≤ |c i| + D*b i + A*s^i * (|c i| + b i) := by
          unfold A
          linarith only [h1,h2,h3,congrArg (· * b i) hDr,show 0 ≤ K*s^i*b i by positivity]
        _ ≤ (1 + A*s^i) * (|c i| + D*b i) := by
          nlinarith only [mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left bi hD) (show 0 ≤ A*s^i by positivity)]
        _ ≤ Real.exp (A*s^i) * (D*B * Real.exp (A * (1-s^i) / (1-s))) :=
          mul_le_mul (by linarith [Real.add_one_le_exp (A*s^i)]) ih (by positivity)
            (Real.exp_pos _).le
        _ = _ := by
          rw [mul_left_comm, ← Real.exp_add, pow_succ]
          congr 2
          field_simp [(sub_pos.mpr p.sl).ne']
          ring
  refine (add_le_add le_rfl (le_mul_of_one_le_left (h.nonneg n) hD)).trans ((stage n).trans ?_)
  change _ ≤ D * Real.exp (A / (1-s)) * B
  rw [mul_right_comm D _ B]
  have hsl := sub_pos.mpr p.sl
  gcongr
  exact mul_le_of_le_one_right hA (sub_le_self _ (by positivity))

theorem remainder (h : ScalarStep K s r δ c b) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (h₀ : |c 0| + b 0 ≤ B) (n : ℕ) : b n ≤ fast K s r * B * r^n := by
  let D := K * amp K s r / (r-s)
  have hk := p.kn
  have hs := p.pos
  have hr := p.rp
  have hB := (add_nonneg (abs_nonneg _) (h.nonneg 0)).trans h₀
  have hD : 0 ≤ D := div_nonneg (mul_nonneg hk p.an) (sub_nonneg.mpr p.gap.le)
  have eq : D * (r-s) = K * amp K s r := div_mul_cancel₀ _ (sub_pos.mpr p.gap).ne'
  suffices b n + D*B*s^n ≤ fast K s r * B * r^n from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction n with
  | zero =>
    change b 0 + D*B*s^0 ≤ (1+D)*B*r^0
    simp only [pow_zero, mul_one]
    linarith [abs_nonneg (c 0)]
  | succ n ih =>
    have hm := mul_le_mul_of_nonneg_left (p.growth h hδ hδ' h₀ n)
      (show 0 ≤ K*s^n by positivity)
    rw [pow_succ,pow_succ]
    linarith only [h.contract n, hm, mul_le_mul_of_nonneg_left ih hr.le,
      congrArg (· * (B*s^n)) eq]

theorem tail (h : ScalarStep K s r δ c b) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (h₀ : |c 0| + b 0 ≤ B) :
    ∃ a, Tendsto c atTop (𝓝 a) ∧ ∀ i, |c i - a| ≤ δ * inc K s r * B * r^i / (1-r) := by
  have step (i : ℕ) : dist (c i) (c (i+1)) ≤ δ * inc K s r * B * r^i := by
    rw [Real.dist_eq, abs_sub_comm]
    refine (h.increment i).trans ?_
    have hk := p.kn
    have hs := p.pos
    have hr := p.rp
    have hb := p.remainder h hδ hδ' h₀ i
    have hc := (le_add_of_nonneg_right (h.nonneg i)).trans (p.growth h hδ hδ' h₀ i)
    have hsr := pow_le_pow_left₀ hs.le p.gap.le i
    unfold inc
    calc
      _ ≤ δ*K*(fast K s r * B * r^i + r^i * (amp K s r * B)) := by gcongr
      _ = _ := by ring
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ p.lt step)
  exact ⟨a,ha,fun i => by simpa [Real.dist_eq] using
    dist_le_of_le_geometric_of_tendsto _ _ p.lt step ha i⟩

theorem epsilon_tail (h : ScalarStep K s r δ c b) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (h₀ : |c 0| + b 0 ≤ B) {z : ℕ → ℝ} (hz : ∀ i, |z i - c i| ≤ δ * b i) :
    ∃ a, Tendsto c atTop (𝓝 a) ∧ ∀ i,
      |z i - a| ≤ δ * (fast K s r + inc K s r / (1-r)) * B * r^i := by
  obtain ⟨a,ha,ht⟩ := p.tail h hδ hδ' h₀
  refine ⟨a,ha,fun i => (abs_sub_le _ (c i) _).trans ?_⟩
  refine (add_le_add ((hz i).trans (mul_le_mul_of_nonneg_left
    (p.remainder h hδ hδ' h₀ i) hδ)) (ht i)).trans_eq ?_
  ring

theorem parity (h : Source K s r c b e) (h₀ : |c 0| + b 0 ≤ B) (i : ℕ) :
    e i ≤ evenAmp K s r * B * (r*r)^i ∧
    |c (i+1)-c i| ≤ (K * evenAmp K s r + inc K s r) * B * (r*r)^i := by
  have hs := p.pos
  have hr := p.rp
  have hk := p.kn
  have hB := (add_nonneg (abs_nonneg _) (h.nonneg 0)).trans h₀
  have forcing (k : ℕ) :
      K*(s^k*b k + (s^k)^2*|c k|) ≤ inc K s r * B * (r*r)^k := by
    have bk := h.nonneg k
    have hb := p.remainder h.toScalarStep zero_le_one le_rfl h₀ k
    have hc := (le_add_of_nonneg_right (h.nonneg k)).trans
      (p.growth h.toScalarStep zero_le_one le_rfl h₀ k)
    have hsr := pow_le_pow_left₀ hs.le p.gap.le k
    rw [mul_pow, sq,inc]
    calc
      _ ≤ K*(r^k*(fast K s r*B*r^k) + r^k*r^k*(amp K s r*B)) := by gcongr
      _ = _ := by ring
  have even : e i ≤ evenAmp K s r * B * (r*r)^i := by
    induction i with
    | zero =>
      rw [pow_zero,mul_one]
      have H : 1 ≤ evenAmp K s r := le_add_of_nonneg_right (div_nonneg p.ic p.eg.le)
      exact (h.even_le 0).trans (((le_add_of_nonneg_left (abs_nonneg _)).trans h₀).trans
        (le_mul_of_one_le_left hB H))
    | succ i ih =>
      refine (h.project i).trans ((add_le_add (mul_le_mul_of_nonneg_left ih
        (mul_nonneg hr.le hs.le)) (forcing i)).trans ?_)
      have eq : evenAmp K s r * (r*r-r*s) = r*r-r*s + inc K s r := by
        rw [evenAmp,add_mul,one_mul,div_mul_cancel₀ _ p.eg.ne']
      rw [pow_succ]
      have hp := p.eg
      linarith only [congrArg (· * (B*(r*r)^i)) eq,
        show 0 ≤ (r*r-r*s)*(B*(r*r)^i) by positivity]
  refine ⟨even,(h.parity i).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left even hk, forcing i]

end Budget
end ConformalPhi4.Abstract
