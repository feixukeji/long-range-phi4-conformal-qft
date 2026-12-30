import ConformalQFT.BridgeSeed
import ConformalPhi4.WardAffine

/-! On a family of marks with a common anchor the periodic step is
additive. The midpoint identity requires integrability at the two ends
only; the pointwise identity is needed only on periodic fields. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local Supported JetBd RootBound reg Controlled along Slice Adj At
  parent down inNoise localRing NoiseBound NoiseLocal Carries)
open Mesh.Quotient (insertNoise insert_at error)
open Cluster Polymer Extraction Ins Reblock
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local instance high] siteEq

section
variable {a L : ℕ} [NeZero a] [NeZero L] {γ : Measure Sm} {s : Slice a L}
    {i : Volume.Site (a*L)} {H U V W : Activities (a*L)}

lemma midpoint (hU : s.Admissible γ (H+U)) (hV : s.Admissible γ (H+V))
    (hu : At i U) (hv : At i V) (X : Finset (Volume.Site a)) :
    s.output γ (H + (1/2:ℂ) • (U+V)) X =
      (1/2:ℂ) * s.output γ (H+U) X + (1/2:ℂ) * s.output γ (H+V) X := by
  have hab : (1/2:ℂ)+1/2 = 1 := by norm_num
  have hh (ζ : Sm) (Y) : Comb (i ∈ Y) (1/2:ℂ) (1/2:ℂ)
      ((H + (1/2:ℂ) • (U+V)) Y ζ) ((H+U) Y ζ) ((H+V) Y ζ) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ⟨fun _ => by ring,fun hn => by simp [hu Y hn,hv Y hn]⟩
  have he : Comb (parent a L i ∈ X) (1/2:ℂ) (1/2:ℂ)
      (s.output γ (H + (1/2:ℂ) • (U+V)) X) (s.output γ (H+U) X) (s.output γ (H+V) X) := by
    unfold Slice.output
    refine Comb.mul_left (Comb.extr_affine Volume.adj_refl hab ?_ _ _ _ _ _ _) _
    intro Y
    unfold Slice.integrated 𝒮 Extraction.act
    refine Comb.sum fun C hC => ?_
    unfold wgt
    split
    next ho =>
      have ht : C ⊆ (polys univ).disjSum univ := mem_powerset.mp (mem_filter.mp (mem_filter.mp hC).1).1
      have hf : C.toLeft ∈ fams Adj univ := mem_fams.mpr
        ⟨fun _ _ => subset_univ _,fun _ hx =>
          (mem_polys.mp (inl_mem_disjSum.mp (ht (mem_toLeft.mp hx)))).2,ho.1⟩
      have hd : C.toRight ⊆ univ \ Polymer.U C.toLeft := fun _ hx =>
        mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp ho.2 hx⟩
      refine Comb.mul_right (Comb.integral (fun ζ => ?_) (hU.2 _ hf _ hd) (hV.2 _ hf _ hd)) _
      simp only [Pi.mul_apply,Finset.prod_apply]
      refine Comb.mul_right (Comb.prod_affine Volume.adj_refl ho.1 hab (hh ζ) ?_) _
      intro hi
      rw [← (mem_filter.mp hC).2]
      exact mem_supp_cl (mem_union_left _ hi)
    exact Comb.zero
  by_cases h : parent a L i ∈ X
  · exact he.1 h
  rw [← (he.2 h).1,← (he.2 h).2,← add_mul,hab,one_mul]

lemma linear_sum (h : s.Admissible γ H) (hU : s.Admissible γ (H+U))
    (hV : s.Admissible γ (H+V)) (hW : s.Admissible γ (H+W))
    (hu : At i U) (hv : At i V) (hw : At i W) (he : W = U+V) :
    s.linear γ H W = s.linear γ H U + s.linear γ H V := by
  funext X
  have h₁ := midpoint hW (V := 0) (by rwa [add_zero]) hw (fun _ _ => rfl) X
  rw [add_zero,add_zero,he] at h₁
  have h₂ := midpoint hU hV hu hv X
  simp only [Slice.linear,Pi.add_apply,Pi.sub_apply,he]
  linear_combination 2*h₂ - 2*h₁

end

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε κ b : ℝ} (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)
    {a : ℕ} [NeZero a] [NeZero P.L] {K W : Activities (a*P.L)}
    {γ : Measure Sm} {j : Sm → ℂ} {B : Finset Blk} {u : E3 → ℝ}

lemma admit_mark (hl : GoodLaw A J a γ) (hy : A.S.rg.size y ≤ 1)
    (hk : Uniform A K) {φ : Sm} (hp : φ ∈ DCutoff.periodicSet a)
    (hw : Controlled (2*P.κ) W) (ht : Volume.HasPowers γ (fun ζ => 1+‖j ζ‖))
    (hj : ∀ Y, W Y ≠ 0 → j ∈ localRing P.L (Y.image (parent a P.L))) :
    (portion A J y a φ).Admissible γ (inNoise (L := P.L) ε φ K + insertNoise P.L ε φ j W) := by
  let r := fun ζ => 1+‖j ζ‖
  have hh := (Uniform.control A hk).unweighted (A := A) (r := r)
    (fun _ => le_add_of_nonneg_right (norm_nonneg _))
  have hb : NoiseBound a A r (fun ψ => insertNoise P.L ε ψ j W) := by
    intro Y
    obtain ⟨d,hd,he⟩ := hw.2 Y
    refine ⟨d,hd,fun ψ hψ ζ hz => ?_⟩
    dsimp only [insertNoise,Pi.mul_apply]
    rw [norm_mul,mul_comm d,mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (he _ (Volume.down_add_periodic hψ hz ε))
      (norm_nonneg _) (ht.1 _)
  refine admissible A J y hl hy hp ht (hh.bound.add hb) ?_
  intro ψ Y
  refine Subring.add_mem _ (hh.localize ψ Y) ?_
  dsimp only
  by_cases hy' : W Y = 0
  · have hz : insertNoise P.L ε ψ j W Y = 0 := by
      funext ζ; simp [insertNoise,inNoise,hy']
    rw [hz]
    exact Subring.zero_mem _
  exact Subring.mul_mem _ (hj Y hy') (hw.1.noise P.odd ε ψ Y)

lemma split_forward (hl : GoodLaw A J a γ) (hy : A.S.rg.size y ≤ 1)
    (hk : Uniform A K) (hw : Controlled (2*P.κ) W)
    (hB : B.Nonempty) (hc : Carries W B) (hj : Volume.Located B u)
    (X : Finset (Volume.Site a)) (φ : Sm) (hp : φ ∈ DCutoff.periodicSet a) :
    let f := FluctuationLaw.smearSource u
    forward A J y γ K (Mesh.Quotient.exponent f) W X φ =
      forward A J y γ K 1 W X φ + forward A J y γ K (error f) W X φ := by
  intro f
  have := hl.1.1
  obtain ⟨z,hz⟩ := hB
  have hi := hc z hz
  obtain ⟨hg,hzero⟩ := hl.1.centered.source hj.1
  have ht := source_powers (FluctuationLaw.smearSource_measurable hj.1) hg hzero
  have hmem := source_mem P.odd hc hj
  have h := admit_gas A J y hl hy hk hp
  have h₁ := admit_mark A J y hl hy hk hp hw (j := 1)
    ⟨fun _ => by positivity,fun n => integrable_const ((1+‖(1:ℂ)‖)^n)⟩ (fun _ _ => Subring.one_mem _)
  have h₂ := admit_mark A J y hl hy hk hp hw ht.2
    (fun Y hy => Subring.sub_mem _ (hmem Y hy) (Subring.one_mem _))
  have h₃ := admit_mark A J y hl hy hk hp hw ht.1 hmem
  refine congrFun (linear_sum h h₁ h₂ h₃ (insert_at hi _ _ _) (insert_at hi _ _ _)
    (insert_at hi _ _ _) ?_) X
  funext Y ζ
  simp only [insertNoise,Pi.add_apply,Pi.mul_apply,error,Pi.sub_apply]
  ring

end
end ConformalQFT.Lattice.Bridge
