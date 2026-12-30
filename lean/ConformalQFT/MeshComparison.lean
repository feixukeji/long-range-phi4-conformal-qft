import ConformalQFT.MeshReference

/-! Comparison of the new local extraction kernels at fixed block length.
The pointwise estimate is quadratic in the input spacing. -/
open MeasureTheory Set Filter Topology
open scoped FourierTransform SchwartzMap Real
namespace ConformalQFT.Lattice.Mesh
open ConformalPhi4 Shell
noncomputable section
set_option maxHeartbeats 1200000

private lemma power_diff {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (j : ℕ) :
    |x^j - y^j| ≤ (j * M^(j-1)) * |x-y| := by
  refine (abs_pow_sub_pow_le x y j).trans ?_
  rw [mul_comm _ |x-y|,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le hx hy) _)
    (by positivity)

private lemma four_diff {x y x' y' M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hx' : |x'| ≤ M) (hy' : |y'| ≤ M) (j : ℕ) :
    |(x^j - y^j) - (x'^j - y'^j)| ≤ j * M^(j-1) * (|x-x'| + |y-y'|) := by
  rw [sub_sub_sub_comm,mul_add]
  exact (abs_sub _ _).trans (add_le_add (power_diff hx hx' j) (power_diff hy hy' j))

private lemma scale_bound {L s C x : ℝ} (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 ≤ L)
    (hx : |x| ≤ C) : |L^(3-2*s)*x| ≤ L^2*C := by
  have hp := zero_lt_one.trans_le hL
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _),← Real.rpow_two L]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hL (by linarith [hs.1]))
    hx (abs_nonneg _) (by positivity)

lemma siteAt_next {L : ℝ} (hL : 0 < L) (k : ℕ) (z : Site) :
    L • siteAt L (k+1) z = siteAt L k z := by
  rw [siteAt,siteAt,smul_smul,spacing,spacing,pow_succ,mul_inv_rev,
    mul_inv_cancel_left₀ hL.ne']

lemma spacing_anti {L : ℝ} (hL : 1 ≤ L) : Antitone (spacing L) :=
  fun _ _ h => inv_anti₀ (pow_pos (zero_lt_one.trans_le hL) _) (pow_le_pow_right₀ hL h)

theorem added_comparison {F : 𝓢(ℝ,ℝ)} (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {L : ℝ} (hL : 1 ≤ L) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5),
      (∀ x y : R3, |limitAdded F s L j x - limitAdded F s L j y| ≤ C * ‖x-y‖) ∧
      ∀ k : ℕ, ∀ z : Site,
        |added F s L k j z - limitAdded F s L j (siteAt L (k+1) z)| ≤ C * spacing L k ^ 2 := by
  obtain ⟨A,hA,ha⟩ := low_estimates hn
  obtain ⟨B,hB,hb⟩ := low_lipschitz F
  have hp := zero_lt_one.trans_le hL
  let M := L^2 * A
  let K := (j:ℝ) * M^(j-1)
  have hM : 0 < M := by unfold M; positivity
  have hk : 0 ≤ K := by unfold K; positivity
  have ham : A ≤ M := le_mul_of_one_le_left hA.le (one_le_pow₀ hL)
  refine ⟨K * (L^2 * (B * L) + B) + K * (M + A) + 1,by positivity,fun s hs => ?_⟩
  have hu := (ha s hs L hL 0 0).2.1
  have hl := hb s ⟨hs.1.le,hs.2⟩
  have hscl (x y : ℝ) {E : ℝ} (he : |x-y| ≤ E) :
      |L^(3-2*s)*x - L^(3-2*s)*y| ≤ L^2*E := by
    rw [← mul_sub]
    exact scale_bound hs hL he
  constructor
  · intro x y
    refine (four_diff (scale_bound hs hL (hu (L • x))) ((hu x).trans ham)
      (scale_bound hs hL (hu (L • y))) ((hu y).trans ham) j).trans ?_
    have h := hscl _ _ (hl (L • x) (L • y))
    rw [← smul_sub,norm_smul_of_nonneg hp.le] at h
    refine (mul_le_mul_of_nonneg_left (add_le_add h (hl x y)) hk).trans ?_
    rw [← mul_assoc B L,← mul_assoc (L^2),← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hk (add_pos hM hA).le])
      (norm_nonneg _)
  intro k z
  obtain ⟨hc,_,he⟩ := ha s hs L hL k z
  obtain ⟨hd,_,hf⟩ := ha s hs L hL (k+1) z
  simp only [added,limitAdded,siteAt_next hp,show 2 * ((3-2*s)/2) = 3-2*s by ring]
  refine (four_diff (scale_bound hs hL hc) (hd.trans ham)
    (scale_bound hs hL (hu (siteAt L k z))) ((hu _).trans ham) j).trans ?_
  have h' := hf.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold spacing; positivity) (spacing_anti hL k.le_succ) 2) hA.le)
  refine (mul_le_mul_of_nonneg_left (add_le_add (hscl _ _ he) h') hk).trans ?_
  rw [← mul_assoc (L^2),← add_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  change K * (M + A) ≤ _
  linarith [mul_nonneg hk (show 0 ≤ L^2 * (B * L) + B by positivity)]

end
end ConformalQFT.Lattice.Mesh
