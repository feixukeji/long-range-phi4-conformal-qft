import ConformalQFT.WightmanConcatenate

/-! Hermiticity on the polynomial domain. Before taking the boundary
limit the inner product is exactly a single vacuum matrix element. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1400000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {r : ℝ}

lemma pair_integral {A : Sites n → H} {B : Sites m → H}
    (ha : Integrable A) (hb : Integrable B) :
    ⟪∫ x, A x,∫ y, B y⟫_ℂ = ∫ x, ∫ y, ⟪A x,B y⟫_ℂ := by
  rw [← inner_conj_symm,← integral_inner ha,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [inner_conj_symm,integral_inner hb]

lemma splice_integral {F : Sites (n+m) → ℂ} (h : Integrable F) :
    (∫ a, F a) = ∫ x : Sites n, ∫ y : Sites m, F (splice x y) := by
  have hm := splice_preserves n m
  have hh := integral_map hm.measurable.aemeasurable (f := F)
    (by rw [hm.map_eq]; exact h.aestronglyMeasurable)
  rw [hm.map_eq] at hh
  exact hh.trans (integral_prod _ (hm.integrable_comp_of_integrable h))

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hd : Δ ≤ 1)
    (h1 : E1 S) (h3 : E3 S)
include hi hc hv he hd h1 h3

lemma height_pair (hr : 0 < r) (f : Tests n) (g : Tests m) (x : Sites n) (y : Sites m) :
    ⟪tensor f x • raised V (height r) x,tensor g y • raised V (height r) y⟫_ℂ =
      ⟪V emptyWord,tensor (splice f g) (splice x y) • raised V (height r) (splice x y)⟫_ℂ := by
  have h (k : ℕ) (u : Sites k) := plane_mem (w := height r) u (by simpa)
  rw [inner_smul_left,inner_smul_right,inner_smul_right,splice_tensor]
  simp only [raised]
  rw [packet_pair hi hc hv he hd h1 h3 (h _ x) (h _ y),joined_plane,
    scalar_offset hi hc hv he hd _ (in_buffer.mp (h _ (splice x y))).2,
    scalar_packet hi hc hv he hd (h _ _),mul_assoc]

lemma smeared_pair (hr : 0 < r) (f : Tests n) (g : Tests m) :
    ⟪rayIntegral (raised V) (tensor f) r,rayIntegral (raised V) (tensor g) r⟫_ℂ =
      ⟪V emptyWord,rayIntegral (raised V) (tensor (splice f g)) r⟫_ℂ := by
  have h (k : ℕ) (u : Tests k) := raised_integrable hi hc hv he hd (tensor u)
    (w := height r) (by simpa)
  unfold rayIntegral
  rw [pair_integral (h _ f) (h _ g),← integral_inner (h _ (splice f g)),
    splice_integral ((h _ (splice f g)).const_inner (V emptyWord) (𝕜 := ℂ))]
  simp_rw [height_pair hi hc hv he hd h1 h3 hr]

lemma products_pair (u v : List Test) :
    ⟪products V u,products V v⟫_ℂ = ⟪V emptyWord,products V (u.reverse ++ v)⟫_ℂ := by
  induction u using List.ofFnRec with
  | h n f =>
    induction v using List.ofFnRec with
    | h m g =>
      rw [← ofFn_splice]
      have h (k : ℕ) (a : Tests k) := product_limit hi hc hv he hd a
      refine tendsto_nhds_unique_of_eventuallyEq ((h _ f).inner (𝕜 := ℂ) (h _ g))
        ((tendsto_const_nhds (x := V emptyWord)).inner (𝕜 := ℂ) (h _ (splice f g))) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact smeared_pair hi hc hv he hd h1 h3 hr f g

lemma hermitian (f : Test) (u v : List Test) :
    ⟪products V (f::u),products V v⟫_ℂ = ⟪products V u,products V (f::v)⟫_ℂ := by
  rw [products_pair hi hc hv he hd h1 h3,products_pair hi hc hv he hd h1 h3]
  simp

end
end ConformalQFT.Spacetime.Wick
