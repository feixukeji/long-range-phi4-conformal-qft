import ConformalPhi4.Point.ManyStep

/-! 任意体背景下，在单个锚块方向精确仿射。两个端点只需
相容积可积。可用于所有混合差分的定标。 -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume.Slice
noncomputable section
open Flow Flow.FC Cluster Polymer Extraction Reblock Ins Classical
local instance (priority := high) mixDecEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {a L : ℕ} [NeZero a] [NeZero L]
  {s : Slice a L} {γ : Measure Sm} {K w : Pol (a*L) (Sm → ℂ)}
  {x : Site (a*L)}

theorem integrated_line (h₁ : s.Admissible γ (K+w)) (h₀ : s.Admissible γ K)
    (hw : At x w) (z : ℂ) (Z : Finset (Site a)) :
    Comb (parent a L x ∈ Z) z (1-z) (s.integrated γ (K+z • w) Z)
      (s.integrated γ (K+w) Z) (s.integrated γ K Z) := by
  have he : z+(1-z) = 1 := by ring
  unfold integrated 𝒮 Extraction.act
  refine Comb.sum fun C hC => ?_
  obtain ⟨⟨hc,_⟩,hz⟩ := by simpa only [mem_filter,mem_powerset] using hC
  unfold wgt
  split_ifs with ho
  swap
  · exact Comb.zero
  have hf : C.toLeft ∈ fams Adj (univ : Finset (Site (a*L))) := by
    refine mem_fams.mpr ⟨fun _ _ => subset_univ _,fun Y hy => ?_,ho.1⟩
    exact (mem_polys.mp (inl_mem_disjSum.mp (hc (mem_toLeft.mp hy)))).2
  have hh : C.toRight ⊆ univ \ U C.toLeft := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp ho.2 hi⟩
  refine Comb.mul_right (Comb.integral (fun ζ => ?_) (h₁.2 _ hf _ hh) (h₀.2 _ hf _ hh)) _
  simp only [Pi.mul_apply,Finset.prod_apply]
  refine Comb.mul_right (Comb.prod_affine (l := x) adj_refl ho.1 he ?_ ?_) _
  · intro Y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ⟨fun _ => by ring,fun hn => by simp [hw Y hn]⟩
  intro h
  rw [← hz]
  exact mem_supp_cl (mem_union_left _ h)

theorem output_line (h₁ : s.Admissible γ (K+w)) (h₀ : s.Admissible γ K)
    (hw : At x w) (z : ℂ) :
    s.output γ (K+z • w) - s.output γ K = z • (s.output γ (K+w) - s.output γ K) := by
  have he : z+(1-z) = 1 := by ring
  funext Z
  have h : Comb (parent a L x ∈ Z) z (1-z) (s.output γ (K+z • w) Z)
      (s.output γ (K+w) Z) (s.output γ K Z) :=
    Comb.mul_left (Comb.extr_affine adj_refl he (integrated_line h₁ h₀ hw z) _ _ _ _ _ _) _
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  by_cases hx : parent a L x ∈ Z
  · rw [h.1 hx]; ring
  obtain ⟨h₂,h₃⟩ := h.2 hx
  rw [← h₂,← h₃,sub_self,mul_zero]

end
end ConformalPhi4.Volume.Slice
