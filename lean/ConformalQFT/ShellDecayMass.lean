import ConformalQFT.ShellMass

/-! Uniform Stieltjes bounds and comparisons of the folded lattice frequencies. -/

namespace ConformalQFT.Lattice.Shell
open MeasureTheory Set ConformalPhi4
open scoped SchwartzMap Real
noncomputable section

lemma mass_ge_sq {η : ℝ} (hη : 0 ≤ η) : η^2 ≤ mass η := by
  have hh : 0 ≤ η/8 := by positivity
  have hs := pow_le_pow_left₀ hh (Real.self_le_sinh_iff.mpr hh) 2
  rw [mass, show η/4 = 2*(η/8) by ring, Real.cosh_two_mul, Real.cosh_sq]
  linarith

lemma coeff_le {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : coeff s ≤ 2*s := by
  have h := Real.le_integral_rpowIntegrand₀₁_one (complement hs)
  rw [show 1-s-1 = -s by ring, mul_neg, neg_div_neg_eq, one_div] at h
  exact (inv_anti₀ (inv_pos.mpr (mul_pos (by norm_num) hs.1)) h).trans_eq (inv_inv _)

lemma freq_ge_period (x : ℝ) (j : ℤ) : 4 * π * |(j : ℝ)| ≤ |freq x j| := by
  by_cases hj : j = 0
  · simp [hj]
  have hj' : 1 ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have ha : 0 ≤ angle x := Real.arccos_nonneg _
  have hb : angle x ≤ π := Real.arccos_le_pi _
  have h := abs_sub (angle x + 2*π*j) (angle x)
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2*π), abs_of_nonneg ha] at h
  rw [freq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith [mul_le_mul_of_nonneg_left hj' Real.pi_pos.le]

lemma freq_ge_int (x : ℝ) (j : ℤ) : |(j : ℝ)| ≤ |freq x j| :=
  (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi] : 1 ≤ 4*π)).trans
    (freq_ge_period x j)

lemma freq_ge_principal (x : ℝ) (j : ℤ) : 4 * angle x ≤ |freq x j| := by
  by_cases hj : j = 0
  · simpa [freq, hj] using le_abs_self (4 * angle x)
  have hj' : 1 ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  exact (mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) (by norm_num : (0:ℝ) ≤ 4)).trans
    ((le_mul_of_one_le_right (by positivity) hj').trans (freq_ge_period x j))

lemma norm_le_two_freq {p : R3} (hp : p ∈ zone) (j : ℤ) :
    ‖p‖ ≤ 2 * |freq (symbol p) j| := by
  have ha : 0 ≤ angle (symbol p) := Real.arccos_nonneg _
  have hcos := Real.one_sub_sq_div_two_le_cos (x := angle (symbol p))
  rw [cos_angle (symbol_bounds p)] at hcos
  have hl : 1/4 * ‖p‖^2 ≤ symbol p := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖p‖)) (symbol_lower hp)
    rw [le_div_iff₀ (by positivity : 0 < π^2)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have hn : ‖p‖ ≤ 2 * (4 * angle (symbol p)) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    linarith
  exact hn.trans (mul_le_mul_of_nonneg_left (freq_ge_principal _ _) (by norm_num))

lemma freq_le_radius (x η : ℝ) (j : ℤ) : |freq x j| ≤ radius x η j := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma eta_le_radius (x η : ℝ) (j : ℤ) : |η| ≤ radius x η j := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Replacing the lattice mass by `η²` and retaining one resolvent
denominator gives a majorant with exactly computable integral. -/
def decayWeight (s ℓ η : ℝ) :=
  2 * η * (coeff s * ((η^2)^(-s) * (η^2 + (ℓ^2)⁻¹)⁻¹))

lemma density_le_decayWeight {s ℓ η : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ) (hη : 0 < η) :
    density s η * ℓ^2 / (1 + (ℓ*η)^2) ≤ decayWeight s ℓ η := by
  have hc := coeff_pos hs
  have h := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hη) (mass_ge_sq hη.le)
    (neg_nonpos.mpr hs.1.le)
  unfold density decayWeight
  calc
    _ ≤ coeff s * (2*η) * (η^2)^(-s) * ℓ^2 / (1 + (ℓ*η)^2) := by gcongr
    _ = _ := by field_simp; ring

/-- The substitution `t = η²` reduces the majorant to the Stieltjes
formula at `x = ℓ⁻²`, uniformly for every `0 < s < 1`. -/
lemma decayWeight_integral {s ℓ : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ) :
    IntegrableOn (decayWeight s ℓ) (Ioi 0) ∧
    (∫ η in Ioi (0:ℝ), decayWeight s ℓ η) = ℓ^(2*s) := by
  let f := fun t : ℝ => coeff s * (t^(-s) * (t + (ℓ^2)⁻¹)⁻¹)
  have hmap : (fun η : ℝ => η^2) '' Ioi 0 = Ioi 0 := by
    refine subset_antisymm (image_subset_iff.mpr fun η hη =>
      sq_pos_of_pos (show 0 < η from hη)) ?_
    exact fun t ht => ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt (le_of_lt ht)⟩
  have hmono : MonotoneOn (fun η : ℝ => η^2) (Ioi 0) :=
    fun _ hx _ _ h => pow_le_pow_left₀ (le_of_lt hx) h _
  have hd (η : ℝ) (_ : η ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun u : ℝ => u^2) (2*η) (Ioi 0) η := by
    simpa using ((hasDerivAt_id' η).fun_pow 2).hasDerivWithinAt (s := Ioi 0)
  have he : (∫ η in Ioi (0:ℝ), decayWeight s ℓ η) = ℓ^(2*s) := by
    have hv := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hmono f
    rw [hmap] at hv
    refine hv.symm.trans ((stieltjes hs (by positivity : 0 < (ℓ^2)⁻¹)).2.trans ?_)
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      Real.rpow_mul hℓ.le, Real.rpow_two]
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (Real.rpow_pos_of_pos hℓ _).ne'), he⟩

end
end ConformalQFT.Lattice.Shell
