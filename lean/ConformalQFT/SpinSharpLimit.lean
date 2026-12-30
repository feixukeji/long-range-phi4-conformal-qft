import ConformalQFT.SpinSharpMoments

/-! Fixed-quartic sharpness. A small field mean at the smaller mass
controls every free-boundary susceptibility at the larger mass.
We take the block limit in a fixed volume first. -/
namespace ConformalQFT.Lattice.SpinSharp
open MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {s g b m m' R δ : ℝ} {E : Finset Site}

lemma finite_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hb : 0 < b) (hbg : b^4 = 12*g)
    (hR : R ∈ Ioc (0:ℝ) 1) (hδ : 0 < δ) (hE : (0:Site) ∈ E)
    (hend : ∀ i : E, (∫ σ, σ i.val ∂finiteLaw s g (shifted b m R) (δ*(R+R^3)) E) < R) :
    (∑ j ∈ E, pair (finiteLaw s g m 0 E) j) ≤ δ⁻¹ := by
  let P := latticeMatrix s g m E
  let i : E := ⟨0,hE⟩
  have he : ∀ᶠ n in atTop, ∀ j : E, avg P b R (δ*(R+R^3)) n (fun x => x j) < R :=
    eventually_all.mpr fun j => (coord_limit hs hg hb hbg m R _ j).eventually (gt_mem_nhds (hend j))
  have ht := (tendsto_finsetSum Finset.univ fun j _ => pair_limit hs hg hb hbg m i j).const_mul δ
  rw [← E.sum_coe_sort, ← one_div, le_div_iff₀ hδ, mul_comm]
  refine le_of_tendsto ht ?_
  filter_upwards [he,atom_eventually P hb (lattice_off hs g m),
    (tendsto_const_div_atTop_nhds_zero_nat b).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),eventually_gt_atTop 0] with n hn hP hn' hn0
  exact row_bound P hb hn0 hP hn'.le hR hδ hn i

private lemma field_le (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1)
    {π : State} (hp : StateLimit (fun n => finiteLaw s g m h (cube n)) atTop π)
    (E : Finset Site) (x : Site) : (∫ σ, σ x ∂finiteLaw s g m h E) ≤ ∫ σ, σ 0 ∂π := by
  refine ge_of_tendsto (field_mean_limit hs hg ⟨hh.1.le,hh.2⟩ hp) ?_
  filter_upwards [SpinStates.eventually_subset (E.image (· + -x))] with n hn
  have ht := finite_translate (m := m) hs hg hh.1.le E (-x) 1 (fun _ => x)
  have hm := finite_mono (m := m) hs hg hh.1.le le_rfl hn 1 (fun _ => 0)
  simp only [Fin.prod_univ_one,add_neg_cancel] at ht hm
  exact ht.ge.trans hm

lemma small_field (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hm : ¬ Magnetized s g m)
    (hR : 0 < R) : ∃ δ > (0:ℝ), ∀ E : Finset Site, ∀ x : Site,
      (∫ σ, σ x ∂finiteLaw s g m (δ*(R+R^3)) E) < R := by
  obtain ⟨π,u,hu,hπ⟩ := plus_exists hs hg m
  obtain ⟨hi,ht⟩ := plus_mean_limit hs hg hu hπ
  have ha : (∫ σ, σ 0 ∂π) ≤ 0 :=
    le_of_not_gt fun h => hm ⟨π,⟨u,hu,hπ⟩,hi,h⟩
  obtain ⟨h,hh,hh'⟩ := ((ht.eventually (gt_mem_nhds (ha.trans_lt hR))).and
    (show ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one)).exists
  have hr : 0 < R+R^3 := by positivity
  refine ⟨h/(R+R^3), div_pos hh'.1 hr, fun E x => ?_⟩
  rw [div_mul_cancel₀ _ hr.ne']
  exact (field_le hs hg hh' (hu h hh'.1) E x).trans_lt hh

lemma of_shift (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hb : 0 < b) (hbg : b^4 = 12*g)
    (hR : R ∈ Ioc (0:ℝ) 1) (hm : ¬ Magnetized s g (shifted b m R)) :
    FiniteSusceptibility s g m := by
  obtain ⟨δ,hδ,h⟩ := small_field hs hg hm hR.1
  obtain ⟨π,hπ⟩ := free_exists hs hg m
  have hp := free_pairs hs hg hπ
  refine ⟨π,hπ,hp,summable_of_sum_le (fun z => (hp z).2) (c := δ⁻¹) (fun F => ?_)⟩
  refine le_of_tendsto (tendsto_finsetSum F (fun z _ => (free_pair_limit hs hg hπ z).2)) ?_
  filter_upwards [SpinStates.eventually_subset F] with r hr
  have hz : (0:Site) ∈ cube r := SpinTemper.mem_cube.mpr fun _ => by simp
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hr (fun z _ _ => ?_))
    (finite_bound hs hg hb hbg hR hδ hz (fun i => h _ i.val))
  simpa [pair,Fin.prod_univ_two] using
    ((finite_correlation (m := m) hs hg le_rfl (cube r)).2 2 ![0,z]).2

/-- For any fixed positive quartic coupling, absence of spontaneous
magnetization implies finite susceptibility at every larger mass. -/
theorem sharp (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hmm : m < m')
    (hm : ¬ Magnetized s g m) : FiniteSusceptibility s g m' := by
  let b := Real.sqrt (Real.sqrt (12*g))
  have hb : 0 < b := by unfold b; positivity
  have hbg : b^4 = 12*g := by
    rw [show (4:ℕ) = 2*2 by norm_num,pow_mul]
    unfold b
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hc : Continuous (shifted b m') := by unfold shifted; fun_prop
  have ht : Tendsto (shifted b m') (𝓝[>] (0:ℝ)) (𝓝 m') := by
    simpa [shifted] using (hc.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  obtain ⟨R,hr,hR⟩ := ((ht.eventually (lt_mem_nhds hmm)).and
    (show ∀ᶠ R in 𝓝[>] (0:ℝ), R ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one)).exists
  exact of_shift hs hg hb hbg hR (fun h => hm (h.anti hs hg hr.le))

end
end ConformalQFT.Lattice.SpinSharp
