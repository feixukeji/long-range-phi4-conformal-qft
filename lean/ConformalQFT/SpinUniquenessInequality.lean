import ConformalQFT.SpinUniquenessFunctional

/-! The finite-volume inequality after summing over the diagrams.
It bounds a positive gap of the two replica energies using its variance,
fourth moments and the branch probability. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] [DecidableEq V]
  {κ : Bond V → ℝ} {g d r R : ℝ} {D : Bond V → Prop} {B : Set V}

def supported (D : Bond V → Prop) (B : Set V) :=
  ∀ e, D e → e.1 ∈ B ∧ ∃ v ∈ B, e.2 = some v

def centeredW (a g : ℝ) (κ : Bond V → ℝ) (D : Bond V → Prop) (d : ℝ) :=
  integralW a g κ (fun u => sumObs D κ 1 0 u ^ 2) -
    2*d * integralW a g κ (sumObs D κ 1 0) + d^2 * integralW a g κ 1

def mixedW (a g : ℝ) (κ : Bond V → ℝ) (D : Bond V → Prop) (d : ℝ) :=
  d * integralW a g κ (fun u => sumObs D κ 0 1 u ^ 2) -
    integralW a g κ (fun u => sumObs D κ 1 0 u * sumObs D κ 0 1 u ^ 2)

lemma diagram_inequality (a : ℝ) (hg : 0 < g) (hk : 0 ≤ κ) (hs : supported D B)
    (hd : 0 ≤ d) (hr : 0 < r) (hR : 0 < R) :
    3*d^2 * integralW a g κ (sumObs D κ 1 0) - 2*d^3 * integralW a g κ 1 ≤
      8 * (momentW a g κ D 2 + momentW a g κ D 1) +
      fourthW a g κ D / R + R^3 * forkW a hg κ B +
      3/2 * (mixedW a g κ D d + d * momentW a g κ D 1 +
        (centeredW a g κ D d + momentW a g κ D 1) / r + r * fourthW a g κ D) := by
  have h1 := sums_card a hg κ D
  have h2 := sums_sq a hg κ D
  have h4 := sums_fourth a hg κ D
  have hL := ((sums_bridges a hg κ D).mul (3*d^2)).sub (sums_const a hg κ (2*d^3))
  have hA := (((h2.mul 8).add (h4.div R)).add ((sums_fork a hg hk B).mul (R^3)))
  have hM := ((sums_overlap a hg κ D).mul d).sub (sums_mixed a hg κ D)
  have hC := ((sums_energy a hg κ D).sub ((sums_bridges a hg κ D).mul (2*d))).add
    (sums_const a hg κ (d^2))
  have hQ := (((hM.add (h1.mul d)).add ((hC.add h1).div r)).add (h4.mul r)).mul (3/2)
  refine hL.mono (hA.add hQ) hk fun n e P hP => ?_
  let S := select D e
  have hi (i) (hi : i ∈ S) : inside e B i := hs _ (Finset.mem_filter.mp hi).2
  have hl := bridge_inequality hP S hi hd hr hR
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp (marked_overlap D e P)).2 hd
  have hb := (abs_le.mp (marked_mixed D e P)).1
  have hc := div_le_div_of_nonneg_right (abs_le.mp (marked_energy D e P)).2 hr.le
  unfold S at hl
  simp only [sub_div,add_div] at hc hl ⊢
  linarith only [hl,ha,hb,hc,sq_nonneg ((select D e).card : ℝ)]

def WInt (a g : ℝ) (κ : Bond V → ℝ) (F : Field V → ℝ) :=
  Integrable (fun u => fullWeight (fun _ => a) g κ u * F u)

section
omit [DecidableEq V]

lemma WInt.add {a : ℝ} {F G : Field V → ℝ} (hf : WInt a g κ F) (hh : WInt a g κ G) :
    WInt a g κ (fun u => F u + G u) := by
  unfold WInt
  simp only [mul_add]
  exact Integrable.add hf hh

lemma WInt.sub {a : ℝ} {F G : Field V → ℝ} (hf : WInt a g κ F) (hh : WInt a g κ G) :
    WInt a g κ (fun u => F u - G u) := by
  unfold WInt
  simp only [mul_sub]
  exact Integrable.sub hf hh

lemma WInt.mul {a : ℝ} {F : Field V → ℝ} (hf : WInt a g κ F) (c : ℝ) :
    WInt a g κ (fun u => c * F u) := by
  unfold WInt
  simp_rw [mul_left_comm _ c]
  exact Integrable.const_mul hf c

lemma WInt.mono {a : ℝ} {F G : Field V → ℝ} (hf : WInt a g κ F) (hh : WInt a g κ G)
    (h : ∀ u, F u ≤ G u) : integralW a g κ F ≤ integralW a g κ G :=
  integral_mono hf hh fun u => mul_le_mul_of_nonneg_left (h u)
    (mul_nonneg (weight_pos _ _ _).le (Real.exp_pos _).le)

lemma WInt.sumObs_pow (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop) (b c : Bit)
    (k : ℕ) : WInt a g κ (fun u => sumObs D κ b c u ^ k) := by
  simpa only [WInt,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (sumObs_int a hg κ D (fun _ : Fin k => b) (fun _ => c)).1

lemma WInt.one (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) : WInt a g κ 1 := by
  simpa only [pow_zero,show (1 : Field V → ℝ) = (fun _ => 1) from rfl] using
    WInt.sumObs_pow a hg κ (fun _ => True) 0 0 0

lemma WInt.factor (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop) (b c : Bit) :
    WInt a g κ (sumObs D κ b c) := by
  simpa only [pow_one] using WInt.sumObs_pow a hg κ D b c 1

lemma WInt.mixed (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop) :
    WInt a g κ (fun u => sumObs D κ 1 0 u * sumObs D κ 0 1 u ^ 2) := by
  have h := (sumObs_int a hg κ D ![1,0,0] ![0,1,1]).1
  simpa only [WInt,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.prod_univ_zero,mul_one,sq] using h

lemma WInt.eval_add {a : ℝ} {F G : Field V → ℝ} (hf : WInt a g κ F) (hh : WInt a g κ G) :
    integralW a g κ (fun u => F u + G u) = integralW a g κ F + integralW a g κ G := by
  simp only [integralW,mul_add]
  exact integral_add hf hh

lemma WInt.eval_sub {a : ℝ} {F G : Field V → ℝ} (hf : WInt a g κ F) (hh : WInt a g κ G) :
    integralW a g κ (fun u => F u - G u) = integralW a g κ F - integralW a g κ G := by
  simp only [integralW,mul_sub]
  exact integral_sub hf hh

lemma eval_mul (a g : ℝ) (κ : Bond V → ℝ) (F : Field V → ℝ) (c : ℝ) :
    integralW a g κ (fun u => c * F u) = c * integralW a g κ F := by
  simp only [integralW, mul_left_comm _ c,integral_const_mul]

lemma mixed_bound (a : ℝ) (hg : 0 < g) (κ : Bond V → ℝ) (D : Bond V → Prop)
    (d : ℝ) (hr : 0 < r) :
    mixedW a g κ D d ≤ centeredW a g κ D d / r +
      r * integralW a g κ (fun u => sumObs D κ 0 1 u ^ 4) := by
  let X := sumObs D κ 1 0
  let Y := sumObs D κ 0 1
  have hX := WInt.factor a hg κ D 1 0
  have h2 := WInt.sumObs_pow a hg κ D 1 0 2
  have h3 := WInt.sumObs_pow a hg κ D 0 1 2
  have h4 := WInt.sumObs_pow a hg κ D 0 1 4
  have hm := WInt.mixed a hg κ D
  have ho := WInt.one a hg κ
  have hL := (h3.mul d).sub hm
  have hc := (h2.sub (hX.mul (2*d))).add (ho.mul (d^2))
  have ht := hL.mono ((hc.mul r⁻¹).add (h4.mul r)) (fun u => by
    change d * Y u ^ 2 - X u * Y u ^ 2 ≤
      r⁻¹ * (X u ^ 2 - 2*d * X u + d^2 * 1) + r * Y u^4
    rw [← sub_le_iff_le_add,← div_eq_inv_mul,le_div_iff₀ hr]
    linarith only [sq_nonneg (d-X u-r*Y u^2),sq_nonneg (d-X u),sq_nonneg (r*Y u^2)])
  rw [(h3.mul d).eval_sub hm,(hc.mul r⁻¹).eval_add (h4.mul r),eval_mul,eval_mul,
    eval_mul,(h2.sub (hX.mul (2*d))).eval_add (ho.mul (d^2)),h2.eval_sub (hX.mul (2*d)),
    eval_mul,eval_mul,← div_eq_inv_mul] at ht
  exact ht

end

theorem finite_inequality (a : ℝ) (hg : 0 < g) (hk : 0 ≤ κ) (hs : supported D B)
    (hd : 0 ≤ d) (hr : 0 < r) (hR : 0 < R) :
    3*d^2 * integralW a g κ (sumObs D κ 1 0) - 2*d^3 * integralW a g κ 1 ≤
      8 * (momentW a g κ D 2 + momentW a g κ D 1) +
      fourthW a g κ D / R + R^3 * forkW a hg κ B +
      3/2 * (d * momentW a g κ D 1 +
        (2*centeredW a g κ D d + momentW a g κ D 1) / r +
        r * (fourthW a g κ D + integralW a g κ (fun u => sumObs D κ 0 1 u ^ 4))) := by
  have h1 := diagram_inequality a hg hk hs hd hr hR
  have h2 := mixed_bound a hg κ D d hr
  simp only [add_div,mul_div_assoc] at h1 h2 ⊢
  linarith only [h1,h2]

end
end ConformalQFT.Lattice.Uniqueness.Tangle
