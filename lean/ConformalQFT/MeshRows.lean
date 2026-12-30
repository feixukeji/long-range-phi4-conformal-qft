import ConformalQFT.MeshPrecision

/-! Rowwise convergence of the twisted precision. The nonzero translates
of the central box count each exterior site at most once. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Filter Topology

noncomputable def precision (s : ℝ) (N : ℕ) := discrete N (fun p => (symbol p)^s)

noncomputable def imageMass (s : ℝ) (N : ℕ) (x : Site) :=
  ∑ y ∈ cube (N/2), |precision s N (x-y) - kinetic s (x-y)|

private abbrev RowShift := {w : Site // w ≠ 0}

private lemma row_index {N : ℕ} (hN : Odd N) (y : Box N) (w : Site) :
    blockIndex N (y.val + N • w) = w :=
  (mem_sites_iff_index hN _ _).mp (Finset.mem_image.mpr ⟨y.val, y.property, add_comm _ _⟩)

private def exteriorSite {N : ℕ} (hN : Odd N) (u : Box N × RowShift) :
    {z : Site // z ∉ cube (N/2)} :=
  ⟨u.1.val + N • u.2.val, by
    intro hin
    have h0 : blockIndex N (u.1.val + N • u.2.val) = 0 := by
      simpa only [smul_zero, add_zero] using row_index hN ⟨_, hin⟩ 0
    exact u.2.property ((row_index hN u.1 u.2.val).symm.trans h0)⟩

private lemma exterior_injective {N : ℕ} (hN : Odd N) :
    Function.Injective (exteriorSite hN) := by
  intro u v h
  have he : u.1.val + N • u.2.val = v.1.val + N • v.2.val := congrArg Subtype.val h
  have hw : u.2.val = v.2.val := by
    rw [← row_index hN u.1 u.2.val, he, row_index hN]
  rw [hw] at he
  exact Prod.ext (Subtype.ext (add_right_cancel he)) (Subtype.ext hw)

private lemma kinetic_abs_summable {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    Summable (fun y => |kinetic s y|) := by
  simpa [harmonic] using (kinetic_expansion hs 0).summable.norm

private lemma entry_bound {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {N : ℕ} (hN : Odd N) (x y : Site) :
    |precision s N (x-y) - kinetic s (x-y)| ≤
      ∑' w : RowShift, |kinetic s (x - (y + N • w.val))| := by
  let g (w : Site) := (-1:ℝ)^(w 1) * kinetic s (x-y - N • w)
  have hi : Function.Injective (fun w : Site => x-y - N • w) :=
    fun _ _ h => nsmul_right_injective hN.pos.ne' (sub_right_inj.mp h)
  have hg : Summable g := by
    refine ((kinetic_abs_summable hs).comp_injective hi).of_norm_bounded fun w => ?_
    simp only [g, Real.norm_eq_abs, abs_mul, abs_neg_one_zpow, one_mul, Function.comp_apply, le_refl]
  have he := hg.tsum_subtype_add_tsum_subtype_compl ({0} : Set Site)
  rw [tsum_singleton, show g 0 = kinetic s (x-y) by simp [g]] at he
  rw [precision, kinetic_twist hs hN]
  change |(∑' w, g w) - kinetic s (x-y)| ≤ _
  rw [← he, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hg.subtype (fun w => w ≠ 0)).norm).trans_eq ?_
  refine tsum_congr fun w => ?_
  simp only [Function.comp_apply, g, Real.norm_eq_abs, abs_mul, abs_neg_one_zpow, one_mul,
    sub_add_eq_sub_sub]

theorem imageMass_bound {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {N : ℕ} (hN : Odd N) (x : Site) :
    imageMass s N x ≤ ∑' y : {z : Site // z ∉ cube (N/2)}, |kinetic s (x-y.val)| := by
  let f (y : {z : Site // z ∉ cube (N/2)}) := |kinetic s (x-y.val)|
  have hi : Function.Injective (fun y : {z : Site // z ∉ cube (N/2)} => x-y.val) :=
    fun _ _ h => Subtype.ext (sub_right_inj.mp h)
  have hf : Summable f := (kinetic_abs_summable hs).comp_injective hi
  have hu := hf.comp_injective (exterior_injective hN)
  refine le_trans ?_ (hu.tsum_le_tsum_of_inj (exteriorSite hN) (exterior_injective hN)
    (fun _ _ => abs_nonneg _) (fun _ => le_rfl) hf)
  change imageMass s N x ≤ ∑' u, (f ∘ exteriorSite hN) u
  rw [hu.tsum_prod, tsum_fintype, imageMass, Finset.sum_subtype _
    (fun y => Iff.rfl : ∀ y, y ∈ cube (N/2) ↔ y ∈ cube (N/2))]
  exact Finset.sum_le_sum fun y _ => entry_bound hs hN x y.val

theorem imageMass_limit {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (x : Site) {N : ℕ → ℕ}
    (hN : ∀ n, Odd (N n)) (ht : Tendsto N atTop atTop) :
    Tendsto (fun n => imageMass s (N n) x) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => cube (N n/2)) atTop atTop := by
    refine tendsto_atTop.2 fun E => ?_
    change ∀ᶠ n in atTop, ∀ y ∈ E, y ∈ cube (N n/2)
    refine E.eventually_all.mpr fun y _ => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (2 * distance y))] with n hn
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hi : (y i).natAbs ≤ distance y :=
      Finset.single_le_sum (f := fun j => (y j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  exact squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun n => imageMass_bound hs (hN n) x)
    ((tendsto_tsum_compl_atTop_zero (fun y => |kinetic s (x-y)|)).comp hc)

end ConformalQFT.Lattice.Mesh
