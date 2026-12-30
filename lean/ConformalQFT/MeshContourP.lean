import ConformalQFT.MeshStep
import ConformalPhi4.BMS.ContoursPotential

/-! Complex interpolation of the mesh block factor. The two exponentials
share a decay bound from the smaller fourth moment. This absorbs the
three powers of the potential difference in the interpolation remainder. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
  BMS.Order.Interpolation BMS.Order.Extract
open scoped ENNReal ContDiff
open private block_gap common_endpoint from ConformalQFT.MeshPBound
open private finite_stable sample_maps sample_mass sample_action sample_quartic
  from ConformalQFT.MeshStability
open private PEstimate.poly from ConformalPhi4.BMS.PBound

variable {M n σ : ℕ} {hσ : 2 ≤ σ} {l : Blk} {X : Finset Blk} {g m z : ℂ}
  {A B d b b' s h t Z r : ℝ}

private lemma potential_sum (hM : Odd M) (g m : ℂ) (b : ℝ) (φ : BMS.Field σ hσ X) :
    -meshPotential M ∅ g m b φ = ∑ i : X, -meshPotential M ∅ g m b (res i φ) := by
  rw [Finset.sum_neg_distrib, meshPotential]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [meshPotential_single, sampleSet, Finset.sdiff_empty]
  congr 1
  exact Finset.sum_congr rfl fun z hz =>
    congrArg (onsite g m b) (res_eval i φ (point_in_cb hM i.val hz)).symm

private lemma quartic_res_le (hM : Odd M) (i : X) (φ : BMS.Field σ hσ X) :
    quartic M ∅ (res i φ) ≤ quartic M ∅ φ := by
  unfold quartic
  rw [Finset.sum_eq_single_of_mem ⟨i.val, Finset.mem_singleton_self _⟩ (Finset.mem_univ _)]
  · refine le_trans ?_ (Finset.single_le_sum (f := fun j : X =>
      (∑ z ∈ sampleSet M ∅ j.val, (fieldTrace φ j (zeroIndex 2) (point M z).ofLp)^4) /
        (M:ℝ)^3) (fun _ _ => by positivity) (Finset.mem_univ i))
    apply le_of_eq
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    exact congrArg (· ^ 4) (res_eval i φ (point_in_cb hM i.val (Finset.mem_sdiff.mp hz).1))
  · exact fun j _ hj => False.elim (hj (Subtype.ext (Finset.mem_singleton.mp j.property)))

lemma gap_jets (hM : Odd M) (hs : 4 ≤ σ) (hx : X.card ≤ 2) (hB : 1 ≤ B) (hd : 0 ≤ d)
    (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B) (hb' : |b'| ≤ B)
    (hh : 0 < h) (hZ : 1 ≤ Z) (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hsh : s*h ≤ Z)
    (ζ φ ξ : BMS.Field σ hσ X) (hz : directionNorm σ hσ X ζ ≤ Z) (he : ξ = ζ+φ ∨ ξ = φ) :
    QEstimate.Jets (directionNorm σ hσ X) φ h n
      (gapFee B * (d/s^3) * Z^5 * (1 + s^4 * quartic M ∅ ξ))
      (fun ψ => -meshPotential M ∅ g m b (ζ+ψ) - -meshPotential M ∅ g m b' ψ) := by
  let a := PEstimate.poly B * (d/s^3) * Z^5
  have hzp := zero_lt_one.trans_le hZ
  have ha : 0 ≤ a := by unfold a PEstimate.poly; positivity
  let F := fun i : X => fun ψ : BMS.Field σ hσ X =>
    -meshPotential M ∅ g m b (res i (ζ+ψ)) - -meshPotential M ∅ g m b' (res i ψ)
  have hf (i : X) : QEstimate.Jets (directionNorm σ hσ X) φ h n
      (a * (1 + s^4 * quartic M ∅ ξ)) (F i) := by
    let T := res (hσ := hσ) i
    have ht (ψ : BMS.Field σ hσ X) : directionNorm σ hσ {i.val} (T ψ) ≤ directionNorm σ hσ X ψ :=
      direction_restrictField (Finset.singleton_subset_iff.mpr i.property) ψ
    have hu : 0 ≤ quartic M ∅ (T ξ) := by unfold quartic; positivity
    have hx' : T ξ = T ζ + T φ ∨ T ξ = T φ := by
      rcases he with rfl | rfl
      · exact Or.inl (map_add T _ _)
      · exact Or.inr rfl
    have hc (c : ℝ) : ContDiff ℝ n (fun ψ : BMS.Field σ hσ {i.val} =>
        -meshPotential M ∅ g m c ψ) :=
      (contDiff_infty.mp (potential_smooth hM hs ∅ g m c) n).neg
    have hj := from_coeff (n := n) (φ := T φ) hh
      (by positivity : 0 ≤ a * (1 + s^4 * quartic M ∅ (T ξ)))
      (((hc b).comp (contDiff_const (c := T ζ) |>.add contDiff_id)).sub (hc b'))
      (fun j _ => block_gap hM hs hB hd hg hm hb hb' hh.le hZ hs₀ hs₁ hsh
        (T ζ) (T φ) (T ξ) ((ht _).trans hz) hx' j)
    have eq : F i = (fun ψ => -meshPotential M ∅ g m b (T ζ+ψ) -
        -meshPotential M ∅ g m b' ψ) ∘ T := by
      funext ψ
      simp only [F, T, Function.comp_apply, map_add]
    rw [eq]
    exact (pull_jets T ht hj).mono (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (quartic_res_le hM i ξ) (by positivity))) ha)
  have eq (ψ : BMS.Field σ hσ X) :
      -meshPotential M ∅ g m b (ζ+ψ) - -meshPotential M ∅ g m b' ψ = ∑ i, F i ψ := by
    rw [potential_sum hM g m b (ζ+ψ), potential_sum hM g m b' ψ, ← Finset.sum_sub_distrib]
  simp_rw [eq]
  refine (BMS.Order.Stability.sum_jets Finset.univ (F := F) (fun i _ => hf i)).mono ?_
  rw [Finset.card_univ, Fintype.card_coe]
  have hq : 0 ≤ quartic M ∅ ξ := by unfold quartic; positivity
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hx : (X.card:ℝ) ≤ 2)
    (by positivity : 0 ≤ a * (1 + s^4 * quartic M ∅ ξ))).trans_eq ?_
  unfold a gapFee
  ring

lemma endpoint (hM : Odd M) (hs : 4 ≤ σ) (W : Width n B d s h t) (G : Couplings B A d b b' g m)
    (hx : X.card ≤ 2) {u : ℝ} (ζ φ : BMS.Field σ hσ X)
    (ha : u ≤ d*quartic M ∅ (ζ+φ)) (hb : u ≤ d*quartic M ∅ φ) :
    Bound n h φ (fun ψ => Complex.exp (-meshPotential M ∅ g m b (ζ+ψ))) (4 * Real.exp (-(u/4))) ∧
    Bound n h φ (fun ψ => Complex.exp (-meshPotential M ∅ g m b' ψ)) (4 * Real.exp (-(u/4))) := by
  obtain ⟨T,hT,he⟩ := sample_maps hM hs (X := X) (hσ := hσ) ∅
  let E (c : ℝ) (y : BMS.Field σ hσ X) := Complex.exp (-meshPotential M ∅ g m c y)
  have e (c : ℝ) (hc : |c| ≤ B) (y : BMS.Field σ hσ X) (hy : u ≤ d*quartic M ∅ y) :
      Bound n h y (E c) (4 * Real.exp (-(u/4))) := by
    refine ⟨by positivity, (contDiff_infty.mp (potential_smooth hM hs ∅ g m c) n).neg.cexp, ?_⟩
    have hcard : active M ∅ X ≤ 2 := (Finset.card_filter_le ..).trans hx
    refine (finite_stable n (directionNorm σ hσ X) T hT (by positivity) (sample_mass hM ∅ X)
      W.big W.dp W.small G.re G.gnorm G.mnorm hc W.hp W.hs y
      (sample_action he g m c) (sample_quartic he y)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul ((pow_le_pow_right₀ one_le_two hcard).trans_eq (by norm_num))
      (Real.exp_le_exp.mpr (by linarith only [hy])) (Real.exp_pos _).le (by norm_num)
  have h₁ := e b G.cov _ ha
  refine ⟨⟨h₁.nn, h₁.smooth.comp (contDiff_const.add contDiff_id), ?_⟩, e b' G.scaled _ hb⟩
  change BMS.Order.fieldJet n h (fun ψ => E b (ζ+ψ)) φ ≤ _
  simpa only [BMS.Order.fieldJet, iteratedFDeriv_comp_add_left] using h₁.jet

theorem single_point (hM : Odd M) (hn : 1 ≤ n) (hs : 4 ≤ σ) (W : Width n B d s h t)
    (ha : 0 < A) (G : Couplings B A d b b' g m)
    (ζ φ : BMS.Field σ hσ {l}) (hZ : 1 ≤ Z) (hz : directionNorm σ hσ {l} ζ ≤ Z)
    (hsh : s*h ≤ Z) (he : s^4 = d ∨ φ = 0) (hr : 0 < r) (hzt : ‖z‖*t ≤ r) :
    Bound n h φ (Mesh.single M g m b b' z ζ) (pFee n B A * powers r * Z^15) := by
  obtain ⟨ξ,hx,h₁,h₂⟩ := common_endpoint hM hs W.dp ζ φ he
  let u := s^4 * quartic M ∅ ξ
  let w := allowance B A * Z^5 * (1+u)
  have hu : 0 ≤ u := by unfold u quartic; positivity
  have hD := allowance_one W.big ha
  have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hZ)) (le_add_of_nonneg_right hu)
  have hcard : ({l} : Finset Blk).card ≤ 2 := by simp
  have hd := W.dp
  have ht := W.tp
  have hs' := W.sp
  have hZ' := zero_lt_one.trans_le hZ
  have hfee := zero_lt_one.trans_le (gapFee_one W.big)
  have hg : gapFee B ≤ allowance B A :=
    le_mul_of_one_le_right hfee.le (le_add_of_nonneg_right ha.le)
  let p := fun ψ => -meshPotential M ∅ g 0 b (ζ+ψ) - -meshPotential M ∅ g 0 b' ψ
  let v := fun ψ => -meshPotential M ∅ 0 m b (ζ+ψ) - -meshPotential M ∅ 0 m b' ψ
  have hp : QEstimate.Jets (directionNorm σ hσ {l}) φ h n (t*w) p := by
    refine (Contour.gap_jets hM hs hcard W.big hd.le G.gnorm (by simpa using hd.le : ‖(0:ℂ)‖ ≤ d)
      G.cov G.scaled W.hp hZ W.sp W.one hsh ζ φ ξ hz hx).mono ?_
    calc
      _ ≤ allowance B A * t * Z^5 * (1+u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hg W.rel (by positivity) (zero_le_one.trans hD)) (by positivity)) (by positivity)
      _ = _ := by unfold w; ring
  have hv : QEstimate.Jets (directionNorm σ hσ {l}) φ h n ((t*w)^2) v := by
    refine (Contour.gap_jets hM hs hcard W.big (by positivity : 0 ≤ A*d^(2-1/6:ℝ))
      (by rw [norm_zero]; positivity : ‖(0:ℂ)‖ ≤ _) G.mass G.cov G.scaled W.hp
        hZ W.sp W.one hsh ζ φ ξ hz hx).mono ?_
    calc
      _ = gapFee B * A * (d^(2-1/6:ℝ)/s^3) * Z^5 * (1+u) := by unfold u; ring
      _ ≤ allowance B A * t^2 * Z^5 * (1+u) := by
        have hg' : gapFee B*A ≤ allowance B A :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hfee.le
        gcongr
        exact W.rel'
      _ = t^2*w := by unfold w; ring
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hw (by decide : 2 ≠ 0)) (sq_nonneg _)
  obtain ⟨hf,hf'⟩ := Contour.endpoint hM hs W G hcard ζ φ h₁ h₂
  have ea (x : BMS.Field σ hσ {l}) (c : ℝ) :
      meshPotential M ∅ g 0 c x + meshPotential M ∅ 0 m c x = meshPotential M ∅ g m c x := by
    rw [Mesh.potential_add, add_zero, zero_add]
  have eq (ψ) : Complex.exp (-meshPotential M ∅ g m b (ζ+ψ)) =
      Complex.exp (-meshPotential M ∅ g m b' ψ) * Complex.exp (p ψ + v ψ) := by
    unfold p v
    rw [← Complex.exp_add]
    congr 1
    linear_combination (ea (ζ+ψ) b) - (ea ψ b')
  have hh := single_estimate hn W.hp hp hv hf' hf eq hr hw (z := z)
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hzt (zero_le_one.trans hw)))
  dsimp only at hh
  have hneg (x y : ℂ) : -x - -y = -(x-y) := by ring
  simp only [p, v, hneg, neg_sq, ← sub_eq_add_neg] at hh
  refine hh.mono ?_
  have hwp := zero_lt_one.trans_le hD
  have := singleFee_pos n
  have := powers_pos hr
  calc
    _ = 4 * singleFee n * allowance B A ^ 3 * powers r * Z^15 *
        (Real.exp (-(u/4)) * (1+u)^3) := by unfold w u; ring
    _ ≤ 4 * singleFee n * allowance B A ^ 3 * powers r * Z^15 * 12^3 :=
      mul_le_mul_of_nonneg_left (decay3 hu) (by positivity)
    _ = _ := by unfold pFee; ring

end ConformalQFT.Lattice.Mesh.Contour
