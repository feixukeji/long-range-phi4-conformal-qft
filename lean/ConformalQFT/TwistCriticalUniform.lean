import ConformalQFT.MeshLocal

/-! A joint limit along varying tests is uniform on compact families
with a common compact support. On a putative bad subsequence, approximate
each limiting value using a constant test at a later pair of indices. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 SpinCompact
noncomputable section

private theorem uniform_of_joint {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    (F : ℕ → ℕ → X → ℝ) (G : X → ℝ) {K : Set X} (hK : IsCompact K)
    (h : ∀ k l : ℕ → ℕ, Tendsto k atTop atTop → Tendsto l atTop atTop →
      ∀ (f : ℕ → X) (x : X), Tendsto f atTop (𝓝 x) → (∀ n, f n ∈ K) →
        Tendsto (fun n => F (k n) (l n) (f n)) atTop (𝓝 (G x))) :
    ∀ δ > (0:ℝ), ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ x ∈ K, |F p.1 p.2 x - G x| < δ := by
  intro δ hδ
  rw [prod_atTop_atTop_eq,eventually_atTop_prod_self]
  by_contra! hbad
  choose k l hk hl f hf hb using hbad
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hl' : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_id
  obtain ⟨x,_,s,hs,hx⟩ := hK.tendsto_subseq hf
  have h₁ := h (k ∘ s) (l ∘ s) (hk'.comp hs.tendsto_atTop) (hl'.comp hs.tendsto_atTop)
    (f ∘ s) x hx (fun i => hf (s i))
  have approx (i : ℕ) : ∃ j ≥ i, dist (F j j (f (s i))) (G (f (s i))) < δ/2 := by
    have ht := h id id tendsto_id tendsto_id (fun _ => f (s i)) (f (s i))
      tendsto_const_nhds (fun _ => hf (s i))
    exact ((eventually_ge_atTop i).and (Metric.tendsto_nhds.mp ht _ (half_pos hδ))).exists
  choose d hd he using approx
  have ht : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  have h₂ := h d d ht ht (f ∘ s) x hx (fun i => hf (s i))
  have hdist := h₁.dist h₂
  rw [dist_self] at hdist
  obtain ⟨i,hi⟩ := (hdist.eventually (gt_mem_nhds (half_pos hδ))).exists
  have ht' := (dist_triangle _ _ _).trans_lt (add_lt_add hi (he i))
  rw [Real.dist_eq,add_halves] at ht'
  exact (hb (s i)).not_gt ht'

theorem uniform_laplace {ν : ConformalQFT.Law} {μ : ℕ → State} {Δ L : ℝ}
    (hjoint : ∀ k l : ℕ → ℕ, Tendsto k atTop atTop → Tendsto l atTop atTop →
      ∀ (f : ℕ → Test) (f' : Test), Tendsto f atTop (𝓝 f') →
      ∀ A : Set R3, IsCompact A → (∀ n, tsupport (f n) ⊆ A) →
      Tendsto (fun n => ∫ σ, Real.exp (sampled Δ (L^(k n)) (f n) σ) ∂μ (k n+l n))
        atTop (𝓝 (∫ φ, Real.exp (φ f') ∂ν))) :
    ∀ K : Set Test, IsCompact K → (∃ A : Set R3, IsCompact A ∧ ∀ f ∈ K, tsupport f ⊆ A) →
      ∀ δ > (0:ℝ), ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ f ∈ K,
        |(∫ σ, Real.exp (sampled Δ (L^p.1) f σ) ∂μ (p.1+p.2)) -
          ∫ φ, Real.exp (φ f) ∂ν| < δ := by
  rintro K hK ⟨A,hA,hs⟩
  refine uniform_of_joint (fun k l f => ∫ σ, Real.exp (sampled Δ (L^k) f σ) ∂μ (k+l))
    (fun f => ∫ φ, Real.exp (φ f) ∂ν) hK ?_
  exact fun k l hk hl f f' hf hmem =>
    hjoint k l hk hl f f' hf A hA (fun n => hs _ (hmem n))

end
end ConformalQFT.Lattice.Mesh.Quotient
