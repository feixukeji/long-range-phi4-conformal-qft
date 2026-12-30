import ConformalQFT.SpinUniquenessBoundary

/-! In the absence of spontaneous magnetization the positive envelope
has small spatially averaged magnetization. A translate of the cube then
works simultaneously for every coordinate in a given finite set. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec SpinTemper
noncomputable section
set_option maxHeartbeats 1600000
variable {s g m K δ : ℝ} {π : State}

private lemma power_identity (n : ℕ) :
    scale n * (scale n * side n ^ 2) = side n ^ (-(1/4):ℝ) * side n ^ 3 := by
  have h := side_pos n
  unfold scale
  rw [← mul_assoc, ← Real.rpow_add h, ← Real.rpow_natCast, ← Real.rpow_natCast (side n) 3,
    ← Real.rpow_add h, ← Real.rpow_add h]
  norm_num

lemma upper_total (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (∑ i, mean s g m (boundary s K n (cube n)) i) <
      ((∫ σ, σ 0 ∂π) + δ) * (cube n).card := by
  obtain ⟨u,hu,hw⟩ := hp
  have ht := (plus_mean_limit (basic_range hs) hg hu hw).2
  obtain ⟨h,hh,hl⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually_lt_const (lt_add_of_pos_right _ (half_pos hδ)))).exists
  change 0 < h at hh
  obtain ⟨M,hM,hth⟩ := shift_threshold s hg m
  let L := M + 3*K*mass s
  have hj := mass_nn hs
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hl0 : M ≤ L := le_add_of_nonneg_right (by positivity)
  let C := L * (3*K * (6*mass s))
  have hs' : Tendsto side atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    unfold side
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hv : Tendsto (fun n => C * side n ^ (-(1/4):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      hs').const_mul C
  filter_upwards [hv.eventually_lt_const (show 0 < h * (δ/2) by positivity)] with n hn
  let D := L * scale n
  have hd : M ≤ D := hl0.trans (le_mul_of_one_le_right (hm.trans hl0) (scale_one n))
  have hd' : 0 ≤ D := hm.trans hd
  have hb (i : cube n) :
      boundary s K n (cube n) i ≤ (2 * A s g m - kinetic s 0) * D + g * D^3 := by
    refine (boundary_le hs hK n i).trans (le_trans ?_ (hth D hd))
    have h1 : 3*K * scale n * mass s ≤ D := by
      unfold D L
      linarith only [mul_nonneg hm (scale_pos n).le]
    exact h1.trans (le_self_pow₀ (hM.trans hd) (by decide : (2:ℕ) ≠ 0))
  have he := total_mean (basic_range hs) hg hh (hu h hh) (boundary_nn hs hK n _) hd' hb
  have hc : 0 < ((cube n).card:ℝ) := by rw [cube_real]; exact pow_pos (side_pos n) _
  have hc' : D * (∑ i, boundary s K n (cube n) i) < h * (δ/2) * (cube n).card := by
    refine (mul_le_mul_of_nonneg_left (boundary_total hs hK n) hd').trans_lt ?_
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hn hc)
    rw [cube_real]
    rw [mul_assoc C,← power_identity]
    unfold D C
    ring
  apply lt_of_mul_lt_mul_left _ hh.le
  have hlow := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hl hc) hh
  linarith only [he,hc',hlow]

lemma small_total (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (hz : (∫ σ, σ 0 ∂π) = 0) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (∑ i, mean s g m (boundary s K n (cube n)) i) <
      δ * (cube n).card := by
  simpa only [hz,zero_add] using upper_total hs hg hp hK hδ

lemma shifted_boundary (s K : ℝ) (n : ℕ) (E : Finset Site) (a : Site) (i : E) :
    boundary s K n (E.image (· + a)) (shiftSites E a i) = boundary s K n E i := by
  unfold boundary
  congr 1
  refine tsum_congr fun z => ?_
  change cross s (E.image (· + a)) (i.val+a) z = _
  have he : i.val + a - z ∈ E.image (· + a) ↔ i.val - z ∈ E := by
    rw [add_sub_right_comm]
    simp
  simp only [cross,he]

lemma shifted_mean (s g m K : ℝ) (n : ℕ) (E : Finset Site) (a : Site) (i : E) :
    mean s g m (boundary s K n (E.image (· + a))) (shiftSites E a i) =
      mean s g m (boundary s K n E) i := by
  have he (t : Space E) : Real.exp (exponent s g m (boundary s K n (E.image (· + a)))
      (shiftSpace E a t)) = Real.exp (exponent s g m (boundary s K n E) t) := by
    rw [exponent,exponent,Real.exp_add,Real.exp_add]
    refine congrArg₂ (· * ·) (shift_weight s g m 0 E a t) (congrArg Real.exp ?_)
    symm
    exact Fintype.sum_equiv (shiftSites E a) _ _ fun j => by rw [shift_apply,shifted_boundary]
  rw [mean,mean,expect,expect,Z,Z,← (shift_volume E a).integral_comp',
    ← (shift_volume E a).integral_comp' (fun t =>
      Real.exp (exponent s g m (boundary s K n (E.image (· + a))) t))]
  simp_rw [he,shift_apply]

lemma cube_add {x y : Site} {r : ℕ} (hx : x ∈ cube r) (hy : y ∈ cube r) :
    x+y ∈ cube (2*r) := by
  refine mem_cube.mpr fun i => ?_
  have := mem_cube.mp hx i
  have := mem_cube.mp hy i
  rw [Pi.add_apply]
  omega

private lemma place (D : Finset Site) (r : ℕ) (hD : D ⊆ cube r)
    (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ht : (D.card:ℝ) * (∑ x ∈ cube (2*r), f x) < (cube r).card * δ) :
    ∃ a ∈ cube r, ∀ x ∈ D, f (x+a) < δ := by
  have hl : (∑ a ∈ cube r, ∑ x ∈ D, f (x+a)) < ∑ _ ∈ cube r, δ := by
    rw [Finset.sum_comm,Finset.sum_const,nsmul_eq_mul]
    refine lt_of_le_of_lt ?_ ht
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    have he : (cube r).image (x+·) ⊆ cube (2*r) := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact cube_add (hD hx) hy
    have hi := Finset.sum_le_sum_of_subset_of_nonneg (f := f) he fun z _ _ => hf z
    rwa [Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)] at hi
  by_contra! h
  refine hl.not_ge (Finset.sum_le_sum fun a ha => ?_)
  obtain ⟨x,hx,hx'⟩ := h a ha
  exact hx'.trans (Finset.single_le_sum (f := fun y => f (y+a)) (fun _ _ => hf _) hx)

theorem good_volume (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (hp : Plus s g m π)
    (hz : (∫ σ, σ 0 ∂π) = 0) (hK : 0 ≤ K) (hδ : 0 < δ) (D : Finset Site) :
    ∃ (E : Finset Site) (b : Space E) (hD : D ⊆ E),
      0 ≤ b ∧ (∀ i : D, mean s g m b ⟨i.val,hD i.property⟩ < δ) ∧
      ∀ σ : Spin, (∀ z, |σ z| ≤ K * w (3/8) z) → ∀ j, |field s 0 E σ j| ≤ b j := by
  let ε := δ / (8 * ((D.card:ℝ)+1))
  have he : 0 < ε := by unfold ε; positivity
  have ht : Tendsto (fun r : ℕ => 2*r) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun r => by change r ≤ 2*r; omega) tendsto_id
  obtain ⟨r,hD,hr⟩ := ((SpinStates.eventually_subset D).and
    (ht.eventually (small_total hs hg hp hz hK he))).exists
  let F := cube (2*r)
  let b := boundary s K (2*r) F
  let f := replace F 0 (mean s g m b)
  have hf (x : Site) : 0 ≤ f x := by
    by_cases hx : x ∈ F
    · simp only [f,replace,dif_pos hx]
      exact mean_nn (basic_range hs) hg m (boundary_nn hs hK _ _) _
    simp [f,replace,hx]
  have htotal : (∑ x ∈ F, f x) < ε * F.card := by
    rw [← Finset.sum_coe_sort]
    simpa only [f,replace,dif_pos (Subtype.property _)] using
      (show (∑ i, mean s g m b i) < ε * F.card from hr)
  have hi : ((F.card):ℝ) ≤ 8 * (cube r).card := by exact_mod_cast cube_double r
  have hsmall : (D.card:ℝ) * (∑ x ∈ F, f x) < (cube r).card * δ := by
    calc
      _ ≤ ((D.card:ℝ)+1) * (∑ x ∈ F, f x) := mul_le_mul_of_nonneg_right
        (by linarith) (Finset.sum_nonneg fun _ _ => hf _)
      _ < ((D.card:ℝ)+1) * (ε * (8 * (cube r).card)) :=
        mul_lt_mul_of_pos_left (htotal.trans_le (mul_le_mul_of_nonneg_left hi he.le)) (by positivity)
      _ = _ := by unfold ε; field_simp
  obtain ⟨a,ha,ha'⟩ := place D r hD f hf hsmall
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
  refine ⟨E,boundary s K (2*r) E,hsub,boundary_nn hs hK _ _,?_,
    fun _ hb => boundary_field hs hK hb hE⟩
  intro i
  let j : F := ⟨i.val+a,cube_add (hD i.property) ha⟩
  have hij : (⟨i.val,hsub i.property⟩ : E) = shiftSites F (-a) j := by
    apply Subtype.ext
    change i.val = i.val + a + -a
    simp
  rw [hij,shifted_mean]
  have hh := ha' i.val i.property
  change f j.val < δ at hh
  simpa only [f,replace,dif_pos j.property] using hh

end
end ConformalQFT.Lattice.Uniqueness
