import ConformalQFT.MeshMode

/-! Three-dimensional tensor interpolation. A product of finite one-dimensional
stencils controls all coefficients on a neighborhood of each evaluation point. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory ConformalPhi4 Set Filter
open scoped SchwartzMap ContDiff InnerProductSpace

noncomputable def coeff (K : 𝓢(ℝ,ℝ)) (d : ℝ) (x : R3) (z : Site) :=
  ∏ i, K (x i / d - z i)

noncomputable def interpolate (K : 𝓢(ℝ,ℝ)) (d : ℝ) (σ : Spin) (x : R3) :=
  ∑' z : Site, coeff K d x z * σ z

noncomputable def wave (K : 𝓢(ℝ,ℝ)) (d : ℝ) (p x : R3) :=
  ∏ i, mode K d (p i) (x i)

lemma coeff_near {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {d : ℝ} (hd : 0 < d) {x : R3} {z : Site} (hz : coeff K d x z ≠ 0) :
    ‖x - d • embed z‖ < 20 * d := by
  unfold coeff at hz
  have hb (i : Fin 3) : ‖(x - d • embed z) i‖^2 ≤ (11*d)^2 := by
    have hi : |x i / d - z i| < 11 := lt_of_not_ge fun h =>
      hz (Finset.prod_eq_zero (Finset.mem_univ i) (hs _ h))
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖x i - d * (z i : ℝ)‖ ≤ _
    rw [Real.norm_eq_abs, show x i - d * (z i : ℝ) = (x i/d - z i)*d by field_simp,
      abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_right hi.le hd.le
  by_contra! h
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 20*d) h 2
  rw [EuclideanSpace.norm_sq_eq] at he
  have hu := he.trans (Finset.sum_le_sum fun i _ => hb i)
  norm_num [Finset.sum_const, nsmul_eq_mul] at hu
  nlinarith [sq_pos_of_pos hd]

open private Mode.local_support from ConformalQFT.MeshModeLocal

lemma coeff_local_stencil {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (d : ℝ) (x : R3) :
    ∀ᶠ y in nhds x, ∀ z ∉ Fintype.piFinset (fun i : Fin 3 => Mode.stencil (x i/d)),
      coeff K d y z = 0 := by
  have h : ∀ᶠ y in nhds x, ∀ i : Fin 3, ∀ j ∉ Mode.stencil (x i/d), K (y i/d-j) = 0 := by
    refine eventually_all.mpr fun i => ?_
    exact ((PiLp.continuous_apply 2 _ i).tendsto x).eventually (Mode.local_support hs d (x i))
  filter_upwards [h] with y hy z hz
  rw [Fintype.mem_piFinset] at hz
  obtain ⟨i, hi⟩ := not_forall.mp hz
  unfold coeff
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hy i _ hi)

lemma coeff_local {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (d : ℝ) (x : R3) :
    ∃ E : Finset Site, ∀ᶠ y in nhds x, ∀ z ∉ E, coeff K d y z = 0 :=
  ⟨_, coeff_local_stencil hs d x⟩

lemma coeff_smooth (K : 𝓢(ℝ,ℝ)) (d : ℝ) (z : Site) :
    ContDiff ℝ ∞ (fun x => coeff K d x z) := by
  unfold coeff
  refine contDiff_prod fun i _ => ?_
  exact (K.smooth ⊤).comp
    (((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff.div_const d).sub contDiff_const)

lemma interpolate_smooth {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (d : ℝ) (σ : Spin) : ContDiff ℝ ∞ (interpolate K d σ) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨E, hE⟩ := coeff_local hs d x
  have he : interpolate K d σ =ᶠ[nhds x] fun y => ∑ z ∈ E, coeff K d y z * σ z := by
    filter_upwards [hE] with y hy
    exact tsum_eq_sum fun z hz => by rw [hy z hz, zero_mul]
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  exact (ContDiff.sum fun z _ => (coeff_smooth K d z).mul contDiff_const).contDiffAt

lemma coeff_cardinal {K : 𝓢(ℝ,ℝ)} (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    {d : ℝ} (hd : 0 < d) (z w : Site) :
    coeff K d (d • embed z) w = if w = z then 1 else 0 := by
  have he (i : Fin 3) :
      K ((d • embed z) i / d - w i) = if z i = w i then 1 else 0 := by
    change K (d * (z i : ℝ) / d - w i) = _
    rw [mul_div_cancel_left₀ _ hd.ne', ← Int.cast_sub, hc]
    simp only [sub_eq_zero]
  simp_rw [coeff, he]
  by_cases hw : w = z
  · simp [hw]
  rw [if_neg hw]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi.symm)

lemma interpolate_cardinal {K : 𝓢(ℝ,ℝ)} (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    {d : ℝ} (hd : 0 < d) (σ : Spin) (z : Site) : interpolate K d σ (d • embed z) = σ z := by
  rw [interpolate, tsum_eq_single z, coeff_cardinal hc hd, if_pos rfl, one_mul]
  intro w hw
  rw [coeff_cardinal hc hd, if_neg hw, zero_mul]

private lemma prod_plane (d : ℝ) (p : R3) (z : Site) :
    ∏ i, plane (p i) (d * z i) = Complex.exp (↑⟪p,d • embed z⟫_ℝ * Complex.I) := by
  have he : ⟪p,d • embed z⟫_ℝ = ∑ i, p i * (d * z i) := by
    simp [PiLp.inner_apply, embed, mul_comm]
  simp only [plane]
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, he]

lemma wave_sum {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (d : ℝ) (p x : R3) :
    wave K d p x = ∑' z : Site, (coeff K d x z : ℂ) * Complex.exp (↑⟪p,d • embed z⟫_ℝ * Complex.I) := by
  let E (i : Fin 3) := Mode.stencil (x i/d)
  let f (i : Fin 3) (j : ℤ) := (K (x i/d-j) : ℂ) * plane (p i) (d*j)
  have he (i : Fin 3) : mode K d (p i) (x i) = ∑ j ∈ E i, f i j := by
    unfold mode
    refine tsum_eq_sum fun j hj => ?_
    rw [(Mode.local_support hs d (x i)).self_of_nhds j hj, Complex.ofReal_zero, zero_mul]
  rw [wave, tsum_eq_sum (s := Fintype.piFinset E)]
  · simp_rw [he]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [f, Finset.prod_mul_distrib, coeff, Complex.ofReal_prod, prod_plane]
  · intro z hz
    rw [(coeff_local_stencil hs d x).self_of_nhds z hz, Complex.ofReal_zero, zero_mul]

end ConformalQFT.Lattice.Mesh
