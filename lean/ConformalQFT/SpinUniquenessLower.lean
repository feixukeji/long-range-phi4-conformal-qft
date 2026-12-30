import ConformalQFT.SpinUniquenessMass

/-! A one-sided large-deviation bound at the free square density. The
finite-volume mass comparison uses small translated boxes well inside
the domain, and is uniform up to a subextensive boundary term. -/

namespace ConformalQFT.Lattice.Uniqueness
open MeasureTheory Set Filter Topology Griffiths Spec SpinCompact SpinStates SpinTemper
open private power_identity from ConformalQFT.SpinUniquenessAverage
noncomputable section
set_option maxHeartbeats 1500000
variable {s g m r c : ℝ} {π : State} {E : Finset Site}

lemma cube_origin (n : ℕ) : (0:Site) ∈ cube n := mem_cube.mpr fun _ => by simp

lemma cube_pos (n : ℕ) : 0 < ((cube n).card:ℝ) := by rw [cube_real]; exact pow_pos (side_pos _) _

lemma side_top : Tendsto side atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  unfold side
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma cube_top : Tendsto (fun n => ((cube n).card:ℝ)) atTop atTop := by
  simp_rw [cube_real]
  exact tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0) |>.comp side_top

lemma cube_ratio (k : ℕ) :
    Tendsto (fun n => ((cube n).card:ℝ) / (cube (n+k)).card) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => (2*(k:ℝ)) / side n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop side_top
  have hu := (ht.const_add 1).inv₀ (by norm_num)
  rw [add_zero,inv_one] at hu
  have hv := hu.pow 3
  rw [one_pow] at hv
  refine hv.congr' (Eventually.of_forall fun n => ?_)
  simp only [cube_real,← div_pow]
  congr 1
  have he : side (n+k) = side n + 2*k := by unfold side; push_cast; ring
  rw [he,← div_self (side_pos n).ne', ← add_div,inv_div]

lemma field_log (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (b : Space E) :
    Real.log (Z s g m (0 : Space E)) ≤ Real.log (Z s g m b) := by
  have ht := tangent hs hg m 0 b
  simpa [zero_mean,sub_nonneg] using ht

lemma field_log_upper (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (b : Space E)
    {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ i, |b i| ≤ (2 * A s g m - kinetic s 0) * D + g * D^3) :
    Real.log (Z s g m b) ≤ Real.log (Z s g m (0 : Space E)) + D * ∑ i, |b i| := by
  have ht := tangent hs hg m b 0
  simp only [Pi.zero_apply,zero_sub,neg_mul,Finset.sum_neg_distrib] at ht
  have he : (∑ i, b i * mean s g m b i) ≤ D * ∑ i, |b i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := mean_bound (b := b) hs hg hd (m := m) (fun j => (le_abs_self _).trans (hb j)) i
    have h2 := mean_bound (b := -b) hs hg hd (m := m) (fun j => (neg_le_abs _).trans (hb j)) i
    rw [neg_mean] at h2
    rw [mul_comm D]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,h1⟩) (abs_nonneg _)
  linarith only [ht,he]

lemma surface_log (hs : s ∈ Ioo (3/4:ℝ) 1) (hg : 0 < g) (m : ℝ)
    {σ : Spin} (hσ : Growth (3/8) σ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Real.log (Z s g m (field s 0 (cube n) σ)) ≤
      Real.log (Z s g m (0 : Space (cube n))) + δ * (cube n).card := by
  obtain ⟨K,hK,hb⟩ := hσ
  obtain ⟨M,hM,hth⟩ := shift_threshold s hg m
  let L := M + 3*K*mass s
  have hj := mass_nn hs
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hk : 0 ≤ K := zero_le_one.trans hK
  have hl : M ≤ L := le_add_of_nonneg_right (by positivity)
  let C := L * (3*K * (6*mass s))
  have hv : Tendsto (fun n => C * side n ^ (-(1/4):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((tendsto_rpow_neg_atTop
      (by norm_num : (0:ℝ) < 1/4)).comp side_top).const_mul C
  filter_upwards [hv.eventually_le_const hδ] with n hn
  let D := L * scale n
  have hd : M ≤ D := hl.trans (le_mul_of_one_le_right (hm.trans hl) (scale_one n))
  have hd' := hm.trans hd
  have hf := boundary_field hs hk hb (n := n) (cube_mono (show n ≤ 2*n by omega))
  have hu (i : cube n) : |field s 0 (cube n) σ i| ≤
      (2 * A s g m - kinetic s 0) * D + g * D^3 := by
    refine ((hf i).trans (boundary_le hs hk n i)).trans (le_trans ?_ (hth D hd))
    refine le_trans ?_ (le_self_pow₀ (hM.trans hd) (by decide : (2:ℕ) ≠ 0))
    unfold D L
    linarith only [mul_nonneg hm (scale_pos n).le]
  refine (field_log_upper (basic_range hs) hg m _ hd' hu).trans (add_le_add_right ?_ _)
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => hf i).trans
    (boundary_total hs hk n)) hd').trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hn (cube_pos n).le)
  rw [cube_real,mul_assoc C,← power_identity]
  unfold D C
  ring

lemma finite_square_lower (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (k n : ℕ) :
    ((cube n).card:ℝ) * localSq (finiteLaw s g m 0 (cube k)) ≤
      ∫ t, sqTotal t ∂law s g m (0 : Space (cube (n+k))) := by
  let E := cube (n+k)
  have hsub : cube n ⊆ E := cube_mono (by omega)
  have hm (z : Site) (hz : z ∈ cube n) :
      localSq (finiteLaw s g m 0 (cube k)) ≤ ∫ σ, σ z ^ 2 ∂finiteLaw s g m 0 E := by
    have h : (cube k).image (· + z) ⊆ E := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact mem_cube.mpr fun i => by
        have := mem_cube.mp hx i
        have := mem_cube.mp hz i
        rw [Pi.add_apply]; omega
    have ht := (finite_translate (m := m) hs hg le_rfl (cube k) z 2 (fun _ => 0)).symm.trans_le
      (finite_mono hs hg le_rfl le_rfl h _ _)
    simpa only [zero_add,Finset.prod_const,Finset.card_univ,Fintype.card_fin,localSq] using ht
  have he : (∫ σ, squares (fun i : E => i.val) σ ∂finiteLaw s g m 0 E) =
      ∫ t, sqTotal t ∂law s g m (0 : Space E) := by
    rw [← zero_law,integral_map (replace_measurable _).aemeasurable
      (squares_cont _).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun t => Finset.sum_congr rfl fun i _ => by
      rw [replace,dif_pos i.property])
  refine le_trans ?_ he.le
  unfold squares
  rw [integral_finsetSum _ fun i _ => (finite_all hs hg m 0 E).power i.val 2,
    Finset.sum_coe_sort E (fun z => ∫ σ, σ z ^ 2 ∂finiteLaw s g m 0 E),
    ← nsmul_eq_mul,← Finset.sum_const]
  exact (Finset.sum_le_sum hm).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)

lemma larger_mass (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hp : Free s g m π)
    (hc : c < localSq π) :
    ∃ r > (0:ℝ), ∀ᶠ n in atTop, c * (cube n).card ≤
      ∫ t, sqTotal t ∂law s g (m+r) (0 : Space (cube n)) := by
  have ht := volume_moment hs hg le_rfl hp (fun _ : Fin 2 => 0)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at ht
  obtain ⟨k,hk⟩ := (ht.eventually_const_lt hc).exists
  obtain ⟨r,hr,hr'⟩ := (eventually_mem_nhdsWithin.and
    ((mass_right hs hg m (cube k) (cube_origin k)).eventually_const_lt hk)).exists
  refine ⟨r,hr,?_⟩
  have hu := (cube_ratio k).mul_const (localSq (finiteLaw s g (m+r) 0 (cube k)))
  rw [one_mul] at hu
  rw [eventually_atTop]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually_const_lt hr')
  refine ⟨N+k,fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  rw [add_comm k i]
  have hl := hN i (by omega)
  rw [div_mul_eq_mul_div,lt_div_iff₀ (cube_pos _)] at hl
  exact hl.le.trans (finite_square_lower hs hg _ _ _)

end
end ConformalQFT.Lattice.Uniqueness
