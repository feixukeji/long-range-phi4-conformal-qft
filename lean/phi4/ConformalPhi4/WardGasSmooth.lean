import ConformalPhi4.WardGasDerivative

/-! Pointwise differentiability in all three physical coordinates,
for each fixed field and box. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}
open Dichotomy
open Volume EndPoint FSp
open Ins Polymer Cluster Extraction
variable {Λ X : Finset Blk} (hΛ : Level Λ)
open private potential_add from ConformalPhi4.BMSPotentialUpdate

abbrev NormDiff {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : E → Y) := Differentiable ℝ f

lemma normdiff_of_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →ₗ[ℝ] ℂ)
    (c : ℝ) (hc : ∀ v, ‖L v‖ ≤ c*‖v‖) : NormDiff L := (L.mkContinuous c hc).differentiable

lemma normdiff_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℂ) :
    NormDiff (fun _ : E => c) := differentiable_const _

lemma rem_differentiable {s : RG} (X : Finset Blk) (φ : BMS.Field s.σ s.hσ X) :
    NormDiff (fun v : s.Rem => v.val X φ) := by
  by_cases hX : IsPoly s.L 0 X
  swap
  · have he (v : s.Rem) := (s.rem_class v).support X hX φ
    simp_rw [he]
    exact normdiff_const _
  let L : s.Rem →ₗ[ℝ] ℂ := {
    toFun := fun v => v.val X φ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let c := (s.ε^2)⁻¹ * largeReg s.κ φ
  have hp := s.pos
  have hn : 0 ≤ c := by unfold c largeReg; positivity
  have hh (v : s.Rem) : ‖L v‖ ≤ c*‖v‖ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn (norm_nonneg _))).mp
    refine (Frame.jet_value _ s.h φ).trans ((fieldJet_le_fieldNorm_mul _ s.κ _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_right (RG.point_cost v hX) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold c; congr 1; ring
  exact normdiff_of_bound L c hh

lemma potential_decompose {σ : ℕ} {hσ : 2 ≤ σ} (φ : BMS.Field σ hσ X) (g m : ℂ) (c : ℝ) :
    potential Set.univ g m c φ =
      g * potential Set.univ 1 0 c φ + m * potential Set.univ 0 1 c φ := by
  rw [← potential_scale,← potential_scale, potential_add,mul_zero,mul_one,mul_one,mul_zero,
    add_zero,zero_add]

lemma smooth_factor {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : V → ℂ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    {σ : ℕ} {hσ : 2 ≤ σ} (φ : BMS.Field σ hσ X) (c : ℝ) :
    Differentiable ℝ (fun t => cellFactor (u t) (v t) c φ) := by
  unfold cellFactor
  simp_rw [show ∀ t, potential Set.univ (u t) (v t) c φ = _ from fun t => potential_decompose φ (u t) (v t) c]
  exact ((hu.mul_const _).add (hv.mul_const _)).neg.cexp

lemma components {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b r : ℝ) :
    NormDiff (fun x : ℝ × ℝ × E => ((a*x.2.1:ℝ):ℂ)) ∧
    NormDiff (fun x : ℝ × ℝ × E => ((b*x.1:ℝ):ℂ)) ∧
    NormDiff (fun x : ℝ × ℝ × E => r • x.2.2) := by
  unfold NormDiff
  refine ⟨?_,?_,?_⟩ <;> fun_prop

lemma dotG_smooth (A : D.Dynamics P ε) : NormDiff (dotG A) :=
  (components (E := A.S.rg.Rem) A.S.rg.a A.S.rg.b A.S.rg.r).1

lemma dotM_smooth (A : D.Dynamics P ε) : NormDiff (dotM A) :=
  (components (E := A.S.rg.Rem) A.S.rg.a A.S.rg.b A.S.rg.r).2.1

lemma dotR_smooth (A : D.Dynamics P ε) : NormDiff (dotR A) :=
  (components (E := A.S.rg.Rem) A.S.rg.a A.S.rg.b A.S.rg.r).2.2

lemma cell_smooth (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (y : Blk) :
    NormDiff (fun x => variedCell A g m n φ x 1 y) :=
  smooth_factor (V := A.Tangent)
    (((dotG_smooth A).const_mul 1).const_add (A.input g m n).g)
    (((dotM_smooth A).const_mul 1).const_add (A.input g m n).m)
    (restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ) _

lemma activity_smooth (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (Y : Finset Blk) :
    NormDiff (fun x => variedActivity A g m n φ x 1 Y) := by
  let u := A.input g m n
  let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ Y φ
  have hg : NormDiff (fun x => u.g + 1*dotG A x) :=
    ((dotG_smooth A).const_mul 1).const_add u.g
  have hm : NormDiff (fun x => u.m + 1*dotM A x) :=
    ((dotM_smooth A).const_mul 1).const_add u.m
  have hq : NormDiff (fun x => localQ P.L 0 (u.g + 1*dotG A x) (A.J.D.C:E3 → ℝ) u.w ψ) := by
    have he (x) := q_scale (L := P.L) (u.g + 1*dotG A x) (A.J.D.C:E3 → ℝ) u.w ψ
    simp_rw [he]
    exact (hg.pow 2).mul_const _
  have hr := (rem_differentiable (s := A.S.rg) Y ψ).comp (dotR_smooth A)
  exact (hq.mul (smooth_factor hg hm ψ (Frame.variance₀ A))).add
    ((hr.const_mul 1).const_add (u.R Y ψ))

lemma normdiff_prod {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E → ℂ} (s : Finset ι) (h : ∀ i, NormDiff (f i)) :
    NormDiff (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact normdiff_const _
  | insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

lemma gas_parametric {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ι → ι → Prop)
    (Λ : Finset ι) (v : E → ι → ℂ) (K : E → Finset ι → ℂ)
    (hv : ∀ i, NormDiff (fun x => v x i)) (hk : ∀ Y, NormDiff (fun x => K x Y)) :
    NormDiff (fun x => gasOn T Λ (v x) (K x)) := by
  unfold gasOn
  exact Differentiable.fun_sum fun S _ => (normdiff_prod _ hv).mul (normdiff_prod _ hk)

lemma gas_smooth (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (Λ : Finset Blk) :
    NormDiff (fun x => gasCurve A g m n Λ φ x 1) := by
  exact gas_parametric (Tch P.L) Λ (fun x => variedCell A g m n φ x 1)
    (fun x => variedActivity A g m n φ x 1) (cell_smooth A g m n φ) (activity_smooth A g m n φ)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
