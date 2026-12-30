import ConformalQFT.RadialKernel

/-! Uniform norm control for exterior points and their radial inverses. -/

namespace ConformalQFT.Radial.ClusterPoint
open MeasureTheory ConformalPhi4 Flow.FC Filter Topology Set
noncomputable section

variable {Δ : ℝ} {S : Moments} {n : ℕ}

/-- The scale factor exactly cancels the possible growth from all nearest
neighbors. The two exceptional orders use their prescribed moments. -/
private lemma separated_bound (hd : 0 < Δ) (hn : NearestNeighborBound Δ S)
    (h₀ : ∀ x, S 0 x = 1) (h₁ : ∀ x, S 1 x = 0) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M > (0 : ℝ), ∀ r > (0 : ℝ), ∀ z : Fin n → R3,
      (∀ i j, i ≠ j → r*c ≤ ‖z i - z j‖) → r^(Δ*n) * |S n z| ≤ M := by
  by_cases h : 2 ≤ n
  swap
  · refine ⟨1, one_pos, fun r _ z _ => ?_⟩
    interval_cases n <;> simp [h₀, h₁]
  obtain ⟨C, hC, hnn⟩ := hn n h
  refine ⟨C * (c^(-Δ))^n, by positivity, fun r hr z hz => ?_⟩
  have hj : z ∈ Conf _ _ := by
    intro i j he
    by_contra hij
    have hp := (mul_pos hr hc).trans_le (hz i j hij)
    rw [he, sub_self, norm_zero] at hp
    exact lt_irrefl _ hp
  have hg (i) : r*c ≤ neighborDistance h z i :=
    Finset.le_inf' _ _ fun j hj => hz _ _ (Finset.mem_erase.mp hj).1.symm
  have hp := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => Real.rpow_nonneg ((mul_pos hr hc).le.trans (hg i)) (-Δ))
    (fun i _ => Real.rpow_le_rpow_of_nonpos (mul_pos hr hc) (hg i) (neg_nonpos.mpr hd.le))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  refine (mul_le_mul_of_nonneg_left ((hnn z hj).trans
    (mul_le_mul_of_nonneg_left hp hC.le)) (Real.rpow_pos_of_pos hr _).le).trans_eq ?_
  rw [Real.mul_rpow hr.le hc.le, mul_pow, ← Real.rpow_mul_natCast hr.le (-Δ),
    neg_mul, Real.rpow_neg hr.le]
  have hne := (Real.rpow_pos_of_pos hr (Δ*n)).ne'
  field_simp

private lemma separation_constant (x : Fin n → R3) (hx : x ∈ Conf _ _) :
    ∃ c ∈ Ioc (0 : ℝ) (1/2), ∀ i j, i ≠ j → 9*c ≤ ‖x i - x j‖ := by
  have hf : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 9*c ≤ ‖x i - x j‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr ((show Function.Injective x from hx).ne he))
    have ht : Tendsto (fun c : ℝ => 9*c) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0 : ℝ)) (continuous_id.const_mul (9 : ℝ) |>.tendsto 0))
    exact (ht.eventually_le_const hp).mono fun _ h _ => h
  exact ((eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))).and hf).exists

lemma inverted_inside {z : R3} (hz : ‖z‖ ∈ Icc (3/2 : ℝ) 3) :
    ‖J z‖ ∈ Ioo (0 : ℝ) 1 := by
  rw [norm_J]
  exact ⟨inv_pos.mpr (by linarith [hz.1]), inv_lt_one_of_one_lt₀ (by linarith [hz.1])⟩

private lemma inversion_separation {z w : R3} (hz : ‖z‖ ∈ Icc (3/2 : ℝ) 3)
    (hw : ‖w‖ ∈ Icc (3/2 : ℝ) 3) : ‖z - w‖ / 9 ≤ ‖J z - J w‖ := by
  have hz' : 0 < ‖z‖ := by linarith [hz.1]
  have hw' : 0 < ‖w‖ := by linarith [hw.1]
  rw [← dist_eq_norm, ← dist_eq_norm, J_eq_inversion, J_eq_inversion,
    EuclideanGeometry.dist_inversion_inversion (norm_pos_iff.mp hz') (norm_pos_iff.mp hw'),
    dist_zero_right, dist_zero_right, one_pow, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left dist_nonneg (mul_pos hz' hw')
    ((mul_le_mul hz.2 hw.2 hw'.le (by norm_num)).trans (by norm_num))

private lemma joined_separation {r c : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hc : c ∈ Ioc (0 : ℝ) (1/2)) {z : Fin n → R3}
    (hz : ∀ i, ‖z i‖ ∈ Icc (3/2 : ℝ) 3)
    (hsep : ∀ i j, i ≠ j → 9 * (r*c) ≤ ‖z i - z j‖) :
    ∀ i j, i ≠ j →
      r*c ≤ ‖Fin.append z (J ∘ z) i - Fin.append z (J ∘ z) j‖ := by
  have cross (i j) : r*c ≤ ‖z i - J (z j)‖ := by
    refine (mul_le_of_le_one_left hc.1.le hr.2).trans (hc.2.trans ?_)
    exact le_trans (by linarith [(hz i).1, (inverted_inside (hz j)).2]) (norm_sub_norm_le _ _)
  intro i j hij
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
  · have h := hsep _ _ (fun he => hij (congrArg _ he))
    linarith [mul_pos hr.1 hc.1]
  · exact cross _ _
  · rw [norm_sub_rev]
    exact cross _ _
  · refine le_trans ?_ (inversion_separation (hz _) (hz _))
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact hsep _ _ (fun he => hij (congrArg _ he))

/-- The exterior configuration stays in a fixed annulus. Within each half
the distances can shrink like `r`, while the two halves stay separated. -/
lemma exterior_bound (hd : 0 < Δ) (hn : NearestNeighborBound Δ S)
    (h₀ : ∀ x, S 0 x = 1) (h₁ : ∀ x, S 1 x = 0)
    (x : Fin n → R3) (hx : x ∈ Conf _ _) :
    ∃ B ≥ (0 : ℝ), ∀ r ∈ Ioc (0 : ℝ) 1, ∀ z : Fin n → R3,
      (∀ i, ‖z i‖ ∈ Icc (3/2 : ℝ) 3) →
      (∀ i j, ‖z i - z j‖ = r * ‖x i - x j‖) →
      r^(Δ*n) * Real.sqrt |S (n+n) (Fin.append z (J ∘ z))| ≤ B := by
  obtain ⟨c, hc, hsep⟩ := separation_constant x hx
  obtain ⟨M, -, hM⟩ := separated_bound hd hn h₀ h₁ (n+n) hc.1
  refine ⟨Real.sqrt M, Real.sqrt_nonneg _, fun r hr z hz he => Real.le_sqrt_of_sq_le ?_⟩
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq, ← Real.rpow_add hr.1,
    ← mul_add, ← Nat.cast_add]
  refine hM r hr.1 _ (joined_separation hr hc hz fun i j hij => ?_)
  rw [he, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hsep i j hij) hr.1.le

end
end ConformalQFT.Radial.ClusterPoint
