import ConformalQFT.BridgeResponseLinear

/-! Share the numerical weight between the background and a normalized
mark. A root bound controls the full mass once the output is anchored. -/
namespace ConformalQFT.Lattice.Bridge.Response
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Pol JetBd Local At Supported RootBound rootSum jetCost)
open Mesh.Quotient.Marks (multiply_root smul_local)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
attribute [local instance high] siteEq
attribute [local irreducible] Dg Volume.fibreLoss

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {a : ℕ} [NeZero a] {δ θ b t κ d : ℝ} {u w : Pol a ℝ}
  {K W : Activities a}

lemma rooted (hm : Mass A κ W b) :
    RootBound ((P.L:ℝ)^5) (jetCost A.S.rg.h κ W) b ∧
    ∀ X, JetBd A.S.rg.h κ X (W X) (jetCost A.S.rg.h κ W X) := by
  obtain ⟨v,hv,hs,hj⟩ := hm
  refine ⟨⟨fun X => ENNReal.toReal_nonneg,fun x => ?_⟩,fun X => (hj X).sharpen⟩
  unfold rootSum
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg
    (f := fun Y : Finset (Volume.Site a) => ((P.L:ℝ)^5)^Y.card * v Y)
    (subset_univ (univ.powerset.filter (fun X : Finset (Volume.Site a) => x ∈ X)))
    (fun Y _ _ => mul_nonneg (by positivity) (hv Y))).trans hs)
  exact sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj X).cost).trans_eq
      (ENNReal.toReal_ofReal (hv X))) (by positivity)

lemma anchored (hw : RootBound ((P.L:ℝ)^5) w 1) (hd : 0 ≤ d)
    {i : Volume.Site a} (hi : At i W) (hj : ∀ X, JetBd A.S.rg.h P.κ X (W X) (d*w X))
    (hb : d ≤ b) : Mass A P.κ W b := by
  have he := multiply_root hw hd
  rw [mul_one] at he
  refine ⟨fun X => if i ∈ X then d*w X else 0,fun X => ite_nonneg (he.nonneg X) le_rfl,
    ?_,fun X => ?_⟩
  · have ht := (he.bound i).trans hb
    simp only [rootSum,Finset.powerset_univ,Finset.sum_filter] at ht
    simp only [mul_ite,mul_zero]
    exact ht
  dsimp only
  split
  · exact hj X
  rename_i hn
  rw [hi X hn]
  exact JetBd.zero A.S.rg.h P.κ X

lemma share (hδ : 0 < δ) (hθ : 0 < θ) (hb : 0 < b)
    (hu : Supported u) (hr : RootBound ((P.L:ℝ)^5) u (δ*θ))
    (hj : ∀ X, JetBd A.S.rg.h P.κ X (K X) (u X))
    (hs : Supported W) (hw : Mass A (2*P.κ) W b) :
    let Z := ((θ/b:ℝ):ℂ) • W
    ∃ w : Pol a ℝ, Supported w ∧ RootBound ((P.L:ℝ)^5) w (2*θ) ∧
      (∀ X, JetBd A.S.rg.h P.κ X (K X) (δ*w X)) ∧
      ∀ X, JetBd A.S.rg.h (2*P.κ) X (Z X) (w X) := by
  intro Z
  let v := jetCost A.S.rg.h (2*P.κ) W
  obtain ⟨h₁,h₂⟩ := rooted hw
  have hv := Volume.jetCost_supported hs A.S.rg.h (2*P.κ)
  have ht := (multiply_root hr (inv_nonneg.mpr hδ.le)).add
    (multiply_root h₁ (div_nonneg hθ.le hb.le))
  rw [inv_mul_cancel_left₀ hδ.ne',div_mul_cancel₀ _ hb.ne',← two_mul] at ht
  refine ⟨(fun X => δ⁻¹ * u X) + (fun X => θ/b * v X),?_,ht,?_,?_⟩
  · intro X hx
    simp only [Pi.add_apply,v,hu X hx,hv X hx,mul_zero,add_zero]
  · intro X
    refine (hj X).mono ?_
    rw [Pi.add_apply,mul_add,mul_inv_cancel_left₀ hδ.ne']
    exact le_add_of_nonneg_right (mul_nonneg hδ.le
      (mul_nonneg (div_nonneg hθ.le hb.le) (h₁.nonneg X)))
  intro X
  refine ((h₂ X).smul ((θ/b:ℝ):ℂ)).mono ?_
  rw [Pi.add_apply,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (hr.nonneg X))

variable (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) [NeZero P.L] {γ : Measure Sm}
  (V : Activities (a*P.L)) {U : Activities (a*P.L)} {i : Volume.Site (a*P.L)} {j : Sm → ℂ}

lemma normalize (hθ : 0 < θ) (hb : 0 < b) (hU : Local U) (hs : Supported U) (hi : At i U)
    (hm : Measurable j) {r : Sm → ℝ} (hj : ∀ ζ, ‖j ζ‖ ≤ t*r ζ) (γ : Measure Sm) :
    let W := ((θ/b:ℝ):ℂ) • U
    let f := ((b/θ:ℝ):ℂ) • j
    Local W ∧ Supported W ∧ At i W ∧ Measurable f ∧
    (∀ ζ, ‖f ζ‖ ≤ (b/θ*t)*r ζ) ∧
    forward A J y γ V f W = forward A J y γ V j U ∧
    direct A J y γ f W = direct A J y γ j U := by
  intro W f
  have e (Y) (ζ φ : Sm) : f ζ * W Y φ = j ζ * U Y φ := by
    simp only [f,W,Pi.smul_apply,smul_eq_mul,mul_mul_mul_comm _ (j ζ),← Complex.ofReal_mul]
    rw [show b/θ*(θ/b) = 1 by field_simp,Complex.ofReal_one,one_mul]
  refine ⟨smul_local hU _,?_,?_,measurable_const.mul hm,?_,?_,?_⟩
  · intro X hx; simp only [W,Pi.smul_apply,hs X hx,smul_zero]
  · intro X hx; simp only [W,Pi.smul_apply,hi X hx,smul_zero]
  · intro ζ
    rw [show f ζ = ((b/θ:ℝ):ℂ) * j ζ from rfl,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hj ζ) (by positivity)
  · have ht (φ) : Mesh.Quotient.insertNoise P.L ε φ f W = Mesh.Quotient.insertNoise P.L ε φ j U :=
      funext fun _ => funext fun _ => e _ _ _
    funext X φ
    rw [forward,forward,ht]
  funext X φ
  simp only [direct,e]

end
end ConformalQFT.Lattice.Bridge.Response
