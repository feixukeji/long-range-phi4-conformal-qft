import ConformalQFT.TwistedTransfer

/-! Choice of the two small numerical parameters for a marked step.
Both are fixed after L, before any source, field, or reference sequence. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Adj At Supported Pol Activities Local Carries reg down nextRegion regionAt block
  fluctBudget smallCost diskRate unitPrice RootBound)
open scoped SchwartzMap ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
set_option Elab.async false
attribute [local irreducible] Dg Volume.fibreLoss System.run Shell.covariance meshPotential meshExtract

def price (L : ℕ) (n : ℕ) := unitPrice ((L:ℝ)^5) 1 n

lemma price_pos {L : ℕ} (hl : 1 ≤ L) (n : ℕ) : 0 < price L n := by
  have : 0 < L := hl
  unfold price unitPrice
  positivity

lemma price_le {L i n : ℕ} (hl : 1 ≤ L) (hi : i ≤ n) : price L i ≤ price L n :=
  Volume.price_mono (one_le_pow₀ (by exact_mod_cast hl)) zero_le_one hi

def rate (θ : ℝ) := 3*2^9/θ

lemma rate_pos' {θ : ℝ} (ht : 0 < θ) : 0 < rate θ := by unfold rate; positivity

lemma parameters (L : ℕ) :
    ∃ θ ∈ Set.Ioc (0:ℝ) 1, ∃ δ ∈ Set.Ioc (0:ℝ) 1,
      27*(fluctBudget L ((L:ℝ)^5) 12 θ (2*θ) (2*θ) 1 + 2*smallCost L ((L:ℝ)^5) θ) ≤ 1 ∧
      δ*rate θ ≤ 1/16 ∧ δ*θ*price L 1 + ((L:ℝ)^5)*(2^9*(10*δ)) ≤ 1/16 := by
  obtain ⟨θ,hθ,hb⟩ := allowance L
  let f := fun δ => δ*θ*price L 1 + ((L:ℝ)^5)*(2^9*(10*δ))
  have h₁ : Continuous f := by unfold f; fun_prop
  have h₂ : Continuous (fun δ => δ * rate θ) := continuous_id.mul continuous_const
  have h₃ : ∀ᶠ δ : ℝ in 𝓝[>] 0, f δ ≤ 1/16 :=
    h₁.continuousWithinAt.tendsto.eventually (ge_mem_nhds (by norm_num [f]))
  have h₄ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*rate θ ≤ 1/16 :=
    h₂.continuousWithinAt.tendsto.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨δ,hδ,hδ₁,hδ₂⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioc 0 1 from
    Ioc_mem_nhdsGT zero_lt_one).and (h₄.and h₃)).exists
  exact ⟨θ,hθ,δ,hδ,hb,hδ₁,hδ₂⟩

lemma shrink_window {θ δ r : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hr : 0 < r)
    (D P V : ℝ) :
    ∃ x₀ > (0:ℝ), ∀ x ∈ Set.Ioc (0:ℝ) x₀, 1 < r*x⁻¹ ∧
      diskRate (r*x⁻¹) ≤ δ*θ ∧ 2*V*x ≤ δ/2 ∧ D*x^(1/2:ℝ) ≤ δ*θ ∧ P*x^(1/4:ℝ) ≤ δ*θ := by
  have h (d p : ℝ) (hp : 0 < p) :
      ∀ᶠ x : ℝ in 𝓝[>] 0, d*x^p ≤ δ*θ := by
    have ht := ((Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul d
    rw [Real.zero_rpow hp.ne',mul_zero] at ht
    exact ht.eventually (ge_mem_nhds (by positivity))
  have hv : ∀ᶠ x : ℝ in 𝓝[>] 0, 2*V*x ≤ δ/2 :=
    (continuous_const.mul continuous_id).continuousWithinAt.tendsto.eventually
      (ge_mem_nhds (by simpa using half_pos hδ))
  refine mem_nhdsGT_iff_exists_Ioc_subset.mp ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),hv,
    h (10*4^8*(2/r)) 1 one_pos,h D (1/2) (by norm_num),h P (1/4) (by norm_num)]
    with x hx hx' hv' h₁ h₂ h₃
  have hp : 0 < x := hx
  refine ⟨by rw [← div_eq_mul_inv,one_lt_div hp]; exact hx',?_,hv',h₂,h₃⟩
  rw [diskRate,div_mul_eq_div_div,div_inv_eq_mul,← mul_assoc]
  rwa [Real.rpow_one] at h₁

variable {a L k : ℕ} [NeZero a] {S : System} [NeZero S.L] {g m κ A T G : ℝ}
    {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {ha : Odd a} {θ δ : ℝ}

omit [NeZero S.L] in
lemma vacuum_width (hA : 1 ≤ A) (hT : 0 < T) (h : scales S g k A)
    (hu : inStage S g m k A) (hc : ∀ j, CovBound (depth S j) A (C S j))
    (hread : ∀ X, IsPoly S.L 0 X → X.card ≤ 8 → ∀ i,
      ‖readout S g m k X i‖ ≤ T*(S.stage g k).x^(11/4-ηB))
    (hv : 2*BMS.Order.Interpolation.vacuumCost S.L A T*(S.stage g k).x ≤ δ/2) :
    ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm S.L l, localZero S g m k W l‖ ≤ δ/2 := by
  intro l _
  have hd : d S = scalingDimension S.ε := Contour.dimension _
  have hC (j) (z) : |Shell.covariance S.F (power S.ε) (scalingDimension S.ε) S.L j z| ≤ A := by
    rw [← hd]; exact (hc j z).1
  have hp := zero_lt_one.trans_le hA
  have hh := Contour.vacuum_bound (F := S.F) h.1 S.odd k hp hT h.dp (hC k) (hC (k+1))
    (h.scaled S.odd.pos hu.1).2.1 hread 1 l
  simp only [Step.vacuum_one] at hh
  unfold localZero C coupling
  rw [hd]
  have hv' := BMS.Order.Interpolation.vacuumCost_pos S.L hp hT
  have hx : (S.stage g k).x ∈ Set.Ioc (0:ℝ) 1 := h.2.2.1
  refine hh.trans ((mul_le_mul_of_nonneg_left (amount_one hx) hv'.le).trans ?_)
  linarith only [hv,mul_le_mul_of_nonneg_left (pow_le_of_le_one hx.1.le hx.2 (by decide : 2 ≠ 0)) hv'.le]

lemma root_smaller {b t z : ℝ} (hu : Roots S.L (S.stage g k).h t κ (torus hs S g m k ha) b z)
    (hb : b ≤ δ*θ) :
    let s := S.stage g k
    let U := torus hs S g m k ha
    ∃ u : Pol a ℝ, Supported u ∧ RootBound ((S.L:ℝ)^5) u (δ*θ) ∧
      ∀ Y, JetBd s.h κ Y (U Y) (u Y) := by
  obtain ⟨_,_,u,_,hu,_,hr,_,hj,_⟩ := hu
  exact ⟨u,hu,⟨hr.nonneg,fun i => (hr.bound i).trans hb⟩,hj⟩

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
