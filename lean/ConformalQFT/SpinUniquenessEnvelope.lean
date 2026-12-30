import ConformalQFT.SpinUniquenessExterior

/-! A family of positive deterministic fields with nearly saturated means
on any fixed set. Parameter `K` also controls the exceptional exterior
samples of any second Gibbs state. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec SpinStates SpinTemper
open private place from ConformalQFT.SpinUniquenessAverage
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {s g m δ ε M K : ℝ} {π : State} {D E : Finset Site}

lemma rare_moment (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (hδ : 0 < δ) (N : ℕ) :
    ∃ (K : ℕ) (M : ℝ), N ≤ K ∧ 0 < M ∧
      M * (∫ σ, rare K σ ∂π) + localSq π / M < δ := by
  have ht : Tendsto (fun M : ℝ => localSq π / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨M,hM,hM'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually_lt_const (half_pos hδ))).exists
  have hl := (rare_zero hs hg (hp.gibbs (basic_range hs) hg)).const_mul M
  rw [mul_zero] at hl
  obtain ⟨K,hK,hK'⟩ := ((eventually_ge_atTop N).and (hl.eventually_lt_const (half_pos hδ))).exists
  exact ⟨K,M,hK,hM,by linarith⟩

lemma means_lower (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (hM : 0 < M) (he : M * (∫ σ, rare K σ ∂π) + localSq π / M < ε)
    {b : Space E} (hb : 0 ≤ b) (hc : Controls s K b) (i : E) :
    mag π - ε ≤ mean s g m b i := by
  obtain ⟨e,_,hn,he',_⟩ := mean_error hs hg hp hb hc i hM
  have h := integral_nonneg_of_ae hn
  linarith only [h,he',he]

lemma choose_envelope (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (D : Finset Site) (hδ : 0 < δ) (N : ℕ) :
    ∃ (K : ℕ) (E : Finset Site) (b : Space E) (hD : D ⊆ E),
      N ≤ K ∧ 0 ≤ b ∧ Controls s K b ∧
      ∀ i : D, ∃ e : Spin → ℝ, Integrable e π ∧ (∀ᵐ σ ∂π, 0 ≤ e σ) ∧
        (∫ σ, e σ ∂π) ≤ δ ∧ ∀ᵐ σ ∂π,
          mean s g m b ⟨i.val,hD i.property⟩ -
            mean s g m (field s 0 E σ) ⟨i.val,hD i.property⟩ ≤ e σ := by
  let ε := δ / (16 * ((D.card:ℝ)+1))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨K,M,hK,hM,hsmall⟩ := rare_moment hs hg hp he N
  have hk := Nat.cast_nonneg (α := ℝ) K
  have ht : Tendsto (fun r : ℕ => 2*r) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun r => by change r ≤ 2*r; omega) tendsto_id
  obtain ⟨r,hD,hr⟩ := ((eventually_subset D).and (ht.eventually (upper_total hs hg hp hk he))).exists
  let F := cube (2*r)
  let b := boundary s K (2*r) F
  let f (x : Site) := if h : x ∈ F then mean s g m b ⟨x,h⟩ - mag π + ε else 0
  have hctrl : Controls s K b := fun _ h => boundary_field hs hk h
    (cube_mono (show 2*r ≤ 2*(2*r) by omega))
  have hf (x : Site) : 0 ≤ f x := by
    by_cases hx : x ∈ F
    · rw [show f x = mean s g m b ⟨x,hx⟩ - mag π + ε from dif_pos hx]
      have hl := means_lower (basic_range hs) hg hp hM hsmall (boundary_nn hs hk _ _) hctrl ⟨x,hx⟩
      linarith
    simp [f,hx]
  have htotal : (∑ x ∈ F, f x) < 2*ε * F.card := by
    rw [← Finset.sum_coe_sort]
    simp only [f,dif_pos (Subtype.property _), Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    change (∑ i, mean s g m b i) < (mag π + ε) * F.card at hr
    linarith only [hr]
  have hi : ((F.card):ℝ) ≤ 8 * (cube r).card := by exact_mod_cast cube_double r
  have hlt : (D.card:ℝ) * (∑ x ∈ F, f x) < (cube r).card * δ := by
    calc
      _ ≤ ((D.card:ℝ)+1) * (∑ x ∈ F, f x) := mul_le_mul_of_nonneg_right
        (by linarith) (Finset.sum_nonneg fun _ _ => hf _)
      _ < ((D.card:ℝ)+1) * (2*ε * (8 * (cube r).card)) :=
        mul_lt_mul_of_pos_left (htotal.trans_le (mul_le_mul_of_nonneg_left hi (by positivity)))
          (by positivity)
      _ = _ := by unfold ε; field_simp; norm_num
  obtain ⟨a,ha,ha'⟩ := place D r hD f hf hlt
  let E := F.image (· + (-a))
  have hsub : D ⊆ E := fun x hx =>
    Finset.mem_image.mpr ⟨x+a,cube_add (hD hx) ha,by simp⟩
  have hE : E ⊆ cube (2*(2*r)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    refine cube_add hy (mem_cube.mpr fun i => ?_)
    have := mem_cube.mp ha i
    rw [Pi.neg_apply]
    omega
  let b' := boundary s K (2*r) E
  have hb' : 0 ≤ b' := boundary_nn hs hk _ _
  have hc' : Controls s K b' := fun _ hb => boundary_field hs hk hb hE
  refine ⟨K,E,b',hsub,hK,hb',hc',fun i => ?_⟩
  let j : F := ⟨i.val+a,cube_add (hD i.property) ha⟩
  have hij : (⟨i.val,hsub i.property⟩ : E) = shiftSites F (-a) j := by
    apply Subtype.ext
    change i.val = i.val + a + -a
    simp
  obtain ⟨e,hei,hen,hee,heb⟩ := mean_error (basic_range hs) hg hp hb' hc' ⟨i.val,hsub i.property⟩ hM
  refine ⟨e,hei,hen,?_,heb⟩
  rw [hee,hij,show mean s g m b' (shiftSites F (-a) j) = mean s g m b j from shifted_mean ..]
  have hh := ha' i.val i.property
  change f j.val < δ at hh
  unfold f at hh
  rw [dif_pos j.property] at hh
  linarith only [hh,hsmall]

end
end ConformalQFT.Lattice.Uniqueness
