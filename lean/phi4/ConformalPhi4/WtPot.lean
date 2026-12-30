/-
带红外权 `θ` 的单位块势能 `∫_x θ(y) V(φ(y)) dy`。
-/
import ConformalPhi4.FamF

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 势能密度。 -/
def qf (g μ c t : ℝ) : ℝ := g * t ^ 4 + (μ - 6 * g * c) * t ^ 2 + (3 * g * c ^ 2 - μ * c)

lemma qf_cont (g μ c : ℝ) : Continuous (qf g μ c) := by unfold qf; fun_prop

variable {g₀ A₀ g μ c : ℝ}

lemma qf_lo (hg : 0 < g₀) (h : Good g₀ A₀ g μ c) (r : ℝ) : -(A₀ ^ 2 / (2 * g₀) + A₀) ≤ qf g μ c r := by
  have h1 := (abs_le.1 h.c2).1
  have h2 := (abs_le.1 h.c0).1
  have h3 := h.lo
  have h4 : 0 ≤ (g₀ * r ^ 2 - A₀) ^ 2 / (2 * g₀) := by positivity
  have h5 : (g₀ * r ^ 2 - A₀) ^ 2 / (2 * g₀) = g₀ / 2 * r ^ 4 - A₀ * r ^ 2 + A₀ ^ 2 / (2 * g₀) := by field_simp; ring
  have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ r ^ 4)
  have h7 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r ^ 2)
  have h8 : 0 ≤ g₀ * r ^ 4 := by positivity
  unfold qf; linarith

lemma qf_up (h : Good g₀ A₀ g μ c) (r : ℝ) : qf g μ c r ≤ 2 * A₀ * (1 + r ^ 4) := by
  have h1 := (abs_le.1 h.c2).2
  have h2 := (abs_le.1 h.c0).2
  have h3 := h.hi
  have h0 := h.A_nonneg
  have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ r ^ 4)
  have h7 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r ^ 2)
  have h8 : A₀ * r ^ 2 ≤ A₀ * (r ^ 4 + 1) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (r ^ 2 - 1)]) h0
  unfold qf; linarith

variable (P : CPar) {L : ℕ} (hL : Odd L) {θ : E3 → ℝ} {M : ℝ}

/-- 带权的势能。 -/
noncomputable def Vw (θ : E3 → ℝ) (g μ c : ℝ) (x : Blk) (φ : Sm) : ℝ := (fsp P L hL).loc x (fun y i => θ y * FSp.cV g μ c y i) φ

lemma Vw_nice (hθ : Continuous θ) (h0 : ∀ y, 0 ≤ θ y) (hM : ∀ y, θ y ≤ M) (hg : 0 < g₀) (h : Good g₀ A₀ g μ c) (x : Blk) : (fld P L hL).Nice {x} (Vw P hL θ g μ c x) := by
  have hA := h.A_nonneg
  have hM0 : 0 ≤ M := (h0 0).trans (hM 0)
  have hc := h.coef hg x
  have h1 : FSp.Coef x (fun y i => θ y * FSp.cV g μ c y i) (M * A₀) :=
    ⟨fun i => hθ.measurable.mul (hc.meas i), fun y hy i => by rw [abs_mul, abs_of_nonneg (h0 y)]; exact mul_le_mul (hM y) (hc.bd y hy i) (abs_nonneg _) hM0⟩
  exact FSp.loc_nice2 (E := fsp P L hL) (by positivity) h1

lemma Vw_val (x : Blk) (φ : Sm) : Vw P hL θ g μ c x φ = ∫ y in cb x, θ y * qf g μ c ((fsp P L hL).evj x.lev y φ) := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [FSp.cV, Matrix.cons_val, qf]; ring

lemma evj0 {x : Blk} (hx : x.lev = 0) (y : E3) (φ : Sm) : (fsp P L hL).evj x.lev y φ = (φ : E3 → ℝ) y := by
  show (L : ℝ) ^ ((x.lev : ℝ) * P.dφ) * (φ : E3 → ℝ) ((L : ℝ) ^ x.lev • y) = _
  rw [hx]; simp

lemma Vw_int (hθ : Continuous θ) (x : Blk) (φ : Sm) : IntegrableOn (fun y => θ y * qf g μ c ((fsp P L hL).evj x.lev y φ)) (cb x) volume :=
  ct_cb (hθ.mul ((qf_cont g μ c).comp (evj_ct hL x.lev φ))) x

/-- 下界。 -/
lemma Vw_lo (hθ : Continuous θ) (h0 : ∀ y, 0 ≤ θ y) (hM : ∀ y, θ y ≤ M) (hg : 0 < g₀) (h : Good g₀ A₀ g μ c) (x : Blk) (φ : Sm) :
    -(M * (A₀ ^ 2 / (2 * g₀) + A₀)) ≤ Vw P hL θ g μ c x φ := by
  have hA := h.A_nonneg
  have hK : 0 ≤ A₀ ^ 2 / (2 * g₀) + A₀ := by positivity
  have e : ∫ y in cb x, -(M * (A₀ ^ 2 / (2 * g₀) + A₀)) = -(M * (A₀ ^ 2 / (2 * g₀) + A₀)) := by rw [integral_const]; simp
  rw [Vw_val, ← e]
  refine integral_mono (integrable_const _) (Vw_int P hL hθ x φ) fun y => ?_
  have h1 := mul_le_mul_of_nonneg_left (qf_lo hg h ((fsp P L hL).evj x.lev y φ)) (h0 y)
  have h2 := mul_le_mul_of_nonneg_right (hM y) hK
  show _ ≤ θ y * _
  rw [mul_neg] at h1; linarith

lemma cb_sub_Cq {x : Blk} (hx : x.lev = 0) : cb x ⊆ FC.Cq 1 x := fun y hy k => by
  obtain ⟨h1, h2⟩ := hy k
  have e : ctr 1 x k = x.pos k := by simp [ctr]
  rw [e, hx, pow_zero, abs_le]; constructor <;> linarith

/-- 上界。 -/
lemma Vw_up (hθ : Continuous θ) (h0 : ∀ y, 0 ≤ θ y) (hM : ∀ y, θ y ≤ M) (h : Good g₀ A₀ g μ c) {x : Blk} (hx : x.lev = 0) (φ : Sm) :
    Vw P hL θ g μ c x φ ≤ M * (2 * A₀) * (1 + Md.q4 x φ) := by
  have hA := h.A_nonneg
  have hM0 : 0 ≤ M := (h0 0).trans (hM 0)
  have hS : MeasurableSet (FC.Cq 1 x) := by rw [Md.Cq1_eq]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcp : IsCompact (FC.Cq 1 x) := by rw [Md.Cq1_eq]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have h4 : Continuous fun y : E3 => (φ : E3 → ℝ) y ^ 4 := (sm_cont φ).pow 4
  have i4 : IntegrableOn (fun y : E3 => (φ : E3 → ℝ) y ^ 4) (FC.Cq 1 x) volume := h4.continuousOn.integrableOn_compact hcp
  have h1 : ∫ y in cb x, (φ : E3 → ℝ) y ^ 4 ≤ Md.q4 x φ := setIntegral_mono_set i4 (ae_of_all _ fun y => by positivity) (HasSubset.Subset.eventuallyLE (cb_sub_Cq hx))
  have e : ∫ y in cb x, M * (2 * A₀) * (1 + (φ : E3 → ℝ) y ^ 4) = M * (2 * A₀) * (1 + ∫ y in cb x, (φ : E3 → ℝ) y ^ 4) := by
    rw [integral_const_mul, integral_add (integrable_const _) (i4.mono_set (cb_sub_Cq hx)), integral_const]; simp
  refine le_trans ?_ ((le_of_eq e).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  rw [Vw_val]
  refine integral_mono (Vw_int P hL hθ x φ) (ct_cb ((continuous_const.add h4).const_mul _) x) fun y => ?_
  show θ y * qf g μ c ((fsp P L hL).evj x.lev y φ) ≤ _
  rw [evj0 P hL hx, mul_assoc]
  have h2 : 0 ≤ 2 * A₀ * (1 + (φ : E3 → ℝ) y ^ 4) := by positivity
  exact (mul_le_mul_of_nonneg_left (qf_up h _) (h0 y)).trans (mul_le_mul_of_nonneg_right (hM y) h2)

/-- 权为 1 处是体的势能。 -/
lemma Vw_one {x : Blk} (h1 : ∀ y ∈ cb x, θ y = 1) : Vw P hL θ g μ c x = (fsp P L hL).loc x (FSp.cV g μ c) := by
  funext φ
  rw [Vw_val, loc_val]
  refine setIntegral_congr_fun (cb_meas x) fun y hy => ?_
  beta_reduce
  rw [h1 y hy, one_mul]; rfl

/-- 对方块求和。 -/
lemma Vw_sum (hθ : Continuous θ) {R : ℕ} (hs : ∀ y, (R : ℝ) < ‖y‖ → θ y = 0) (φ : Sm) :
    ∑ x ∈ Bxk R, Vw P hL θ g μ c x φ = ∫ y, θ y * qf g μ c ((φ : E3 → ℝ) y) := by
  have hd : (Bxk R : Set Blk).Pairwise fun x x' => Disjoint (cb x) (cb x') := fun x hx x' hx' hne => by
    refine Set.disjoint_left.2 fun y hy hy' => hne (Blk.ext ((mem_Bxk.1 hx).1.trans (mem_Bxk.1 hx').1.symm) (funext fun k => ?_))
    obtain ⟨a1, a2⟩ := hy k; obtain ⟨b1, b2⟩ := hy' k
    have c1 : (x.pos k : ℝ) < x'.pos k + 1 := by linarith
    have c2 : (x'.pos k : ℝ) < x.pos k + 1 := by linarith
    have c1' : x.pos k < x'.pos k + 1 := by exact_mod_cast c1
    have c2' : x'.pos k < x.pos k + 1 := by exact_mod_cast c2
    omega
  have h1 : ∀ x ∈ Bxk R, Vw P hL θ g μ c x φ = ∫ y in cb x, θ y * qf g μ c ((φ : E3 → ℝ) y) := fun x hx => by
    rw [Vw_val]; simp only [evj0 P hL (mem_Bxk.1 hx).1]
  have hc : Continuous fun y : E3 => θ y * qf g μ c ((φ : E3 → ℝ) y) := hθ.mul ((qf_cont g μ c).comp (sm_cont φ))
  rw [Finset.sum_congr rfl h1, ← integral_biUnion_finset _ (fun x _ => cb_meas x) hd fun x _ => ct_cb hc x]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  have h2 : (R : ℝ) < ‖y‖ := by
    by_contra h2
    obtain ⟨x, hx, hyx⟩ := Bxk_cov (not_lt.1 h2)
    exact hy (Set.mem_iUnion₂.2 ⟨x, hx, hyx⟩)
  rw [hs y h2, zero_mul]

end FC

end Flow

end ConformalPhi4
