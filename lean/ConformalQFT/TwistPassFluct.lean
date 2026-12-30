import ConformalQFT.TwistPassInitial

/-! The finite fluctuation sum. Its measurable envelope is placed on
the union of occupied blocks, including for disconnected unions. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Cluster Polymer Extraction Reblock
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5900
set_option Elab.async false

def NoiseLimit (κ α : ℝ) (X : Finset Blk) (f : ℕ → Sm → ℂ) (g : Sm → ℂ) :=
  Moves f g ∧ Tame κ α X 3 f

variable {L : ℕ} {κ α : ℝ} {X : Finset Blk} {f f' : ℕ → Sm → ℂ} {g g' : Sm → ℂ}

lemma NoiseLimit.add (h : NoiseLimit κ α X f g) (h' : NoiseLimit κ α X f' g') :
    NoiseLimit κ α X (fun n ζ => f n ζ + f' n ζ) (fun ζ => g ζ + g' ζ) :=
  ⟨fun r hr _ _ hζ => (h.1 r hr hζ).add (h'.1 r hr hζ),h.2.add h'.2⟩

lemma NoiseLimit.neg_const (hk : 0 < κ) (ha : 0 < α) (X : Finset Blk)
    {z : ℕ → ℂ} {a : ℂ} (hz : Tendsto z atTop (𝓝 a)) :
    NoiseLimit κ α X (fun n _ => -z n) (fun _ => -a) := by
  refine ⟨fun _ hr _ _ _ => hz.neg.comp hr,‖a‖+1,by positivity,?_⟩
  filter_upwards [hz.norm.eventually_le_const (lt_add_one _)] with n hn
  refine ⟨measurable_const,fun ζ => ?_⟩
  rw [norm_neg]
  exact hn.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (weight_one hk ha X ζ)))

variable {μ : ℕ → Measure Sm} {P : Measure Sm} [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure P]
    {K : ℕ → Mark} {K' : Mark} {p : ℕ → Blk → Sm → ℂ} {p' : Blk → Sm → ℂ}
    (hK : ∀ Y, (∀ y ∈ Y, y.lev = 0) → NoiseLimit κ α Y (fun n => K n Y) (K' Y))
    (hp : ∀ x, x.lev = 0 → NoiseLimit κ α {x} (fun n => p n x) (p' x))
    (ho : Odd L) (hw : PatchWeak μ P) (hm : Moments κ α μ)

include ho hw hm hK hp in
lemma family_average {S : Finset (Finset Blk ⊕ Blk)} (hc : Ok (Tch L) S)
    (hx : ∀ x ∈ occ S, x.lev = 0) :
    Tendsto (fun i => ∫ ζ, (∏ Y ∈ S.toLeft, K i Y ζ) * ∏ x ∈ S.toRight, p i x ζ ∂μ i)
      atTop (𝓝 (∫ ζ, (∏ Y ∈ S.toLeft, K' Y ζ) * ∏ x ∈ S.toRight, p' x ζ ∂P)) := by
  have h₁ (Y) (hY : Y ∈ S.toLeft) :=
    hK Y (fun x h => hx _ (mem_union_left _ (mem_U.mpr ⟨Y,hY,h⟩)))
  have h₂ (x) (hi : x ∈ S.toRight) := hp x (hx x (mem_union_right _ hi))
  have hf := polymer_product ho (f := fun Y n => K n Y) hc.1 (fun Y hy => (h₁ Y hy).2)
  have hg := site_product (s := S.toRight) (f := fun x i => p i x) fun x hi => (h₂ x hi).2
  refine (hf.disjoint hg hc.2.symm).average hw hm hx ?_
  intro r hr φ ψ hφ
  exact (tendsto_finsetProd _ (fun Y hy => (h₁ Y hy).1 r hr hφ)).mul
    (tendsto_finsetProd _ (fun x hi => (h₂ x hi).1 r hr hφ))

include ho hw hm hK hp in
lemma fluct_moves {v : ℕ → Blk → ℂ} {v' : Blk → ℂ}
    (hv : ∀ x, Tendsto (fun i => v i x) atTop (𝓝 (v' x)))
    {Λ : Finset Blk} (hΛ : ∀ x ∈ Λ, x.lev = 0) (Z : Finset Blk) :
    Tendsto (fun i => fluctStep L (μ i) Λ (v i) (K i) (p i) Z) atTop
      (𝓝 (fluctStep L P Λ v' K' p' Z)) := by
  unfold fluctStep 𝒮 Extraction.act
  refine tendsto_finsetSum _ fun S hS => ?_
  by_cases hc : Ok (Tch L) S
  swap
  · simp only [wgt,if_neg hc]; exact tendsto_const_nhds
  have hsub := mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1
  have hx : ∀ x ∈ occ S, x.lev = 0 := by
    intro x hx
    apply hΛ
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨Y,hY,hy⟩ := mem_U.mp hx
      have hY' : Y ∈ polys Λ := by simpa using hsub (mem_toLeft.mp hY)
      exact (mem_polys.mp hY').1 hy
    simpa using hsub (mem_toRight.mp hx)
  have h := family_average hK hp ho hw hm hc hx
  simp only [wgt,if_pos hc,Pi.mul_apply,Finset.prod_apply]
  exact h.mul (tendsto_finsetProd _ fun x _ => hv x)

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
