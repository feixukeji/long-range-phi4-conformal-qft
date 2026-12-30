import ConformalQFT.ShellCovariance

/-! Covariances between lattice sites measured in the original integer
coordinates. At scale `k` the sites represent the mesh `L⁻ᵏ ℤ³`.
The first shell starts at length zero and includes the diagonal term. -/
open MeasureTheory Set Filter Topology
namespace ConformalQFT.Lattice.Shell
noncomputable section
set_option maxHeartbeats 1100000

def lower (L : ℝ) (k : ℕ) := if k = 0 then 0 else L^k

def block (F : ℝ → ℝ) (s Δ L : ℝ) (k : ℕ) (A : Set ℝ) (z : Site) :=
  (L^k)^(2*Δ) * (∫ ℓ in A, kernel F s ℓ z / ℓ)

def covariance (F : ℝ → ℝ) (s Δ L : ℝ) (k : ℕ) :=
  block F s Δ L k (Ioi (lower L k))

def fluctuation (F : ℝ → ℝ) (s Δ L : ℝ) (k : ℕ) :=
  block F s Δ L k (Ioc (lower L k) (L^(k+1)))

variable {F : ℝ → ℝ} {s L : ℝ}

lemma lower_nonneg (hL : 1 ≤ L) (k : ℕ) : 0 ≤ lower L k := by
  unfold lower
  split
  · exact le_rfl
  · exact (zero_le_one.trans (one_le_pow₀ hL))

lemma lower_le (hL : 1 ≤ L) (k : ℕ) : lower L k ≤ L^(k+1) := by
  unfold lower
  split
  · exact zero_le_one.trans (one_le_pow₀ hL)
  · exact pow_le_pow_right₀ hL (by omega)

lemma covariance_zero (hs : s ∈ Ioo (3/4:ℝ) 1) (hm : Measurable F)
    (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (Δ L : ℝ) :
    covariance F s Δ L 0 = full s := by
  funext z
  simp only [covariance,block,lower,if_true,pow_zero,Real.one_rpow,one_mul,
    (kernel_partition hs hm hF z).2]

lemma split (hs : s ∈ Ioo (3/4:ℝ) 1) (hm : Measurable F)
    (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (Δ : ℝ) (hL : 1 ≤ L) (k : ℕ) (z : Site) :
    covariance F s Δ L k z =
      fluctuation F s Δ L k z + L^(-2*Δ) * covariance F s Δ L (k+1) z := by
  have hi := (kernel_partition hs hm hF z).1
  have hp := zero_lt_one.trans_le hL
  have ht := Ioi_subset_Ioi (lower_nonneg hL k)
  have he : L^(-2*Δ) * (L^(k+1))^(2*Δ) = (L^k)^(2*Δ) := by
    rw [pow_succ',Real.mul_rpow hp.le (by positivity),← mul_assoc,← Real.rpow_add hp,
      neg_mul,neg_add_cancel,Real.rpow_zero,one_mul]
  rw [covariance,fluctuation,covariance,block,block,block,← mul_assoc,he,
    show lower L (k+1) = L^(k+1) by simp [lower],← mul_add,← setIntegral_union
      Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set (Ioc_subset_Ioi_self.trans ht))
      (hi.mono_set ((Ioi_subset_Ioi (lower_le hL k)).trans ht)),Ioc_union_Ioi_eq_Ioi (lower_le hL k)]

lemma block_even (F : ℝ → ℝ) (s Δ L : ℝ) (k : ℕ) (A : Set ℝ) (z : Site) :
    block F s Δ L k A (-z) = block F s Δ L k A z := by
  simp only [block,kernel,even]

lemma block_positive (hs : s ∈ Ioo (3/4:ℝ) 1) (hm : Measurable F)
    (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (Δ : ℝ) (hL : 1 ≤ L) (k : ℕ)
    {A : Set ℝ} (hA : A ⊆ Ioi 0) (n : ℕ) (x : Fin n → Site) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * block F s Δ L k A (x i-x j) := by
  simp only [block,mul_left_comm (a _ * a _) ((L^k)^(2*Δ)),← Finset.mul_sum]
  refine mul_nonneg (Real.rpow_nonneg (pow_nonneg (zero_le_one.trans hL) _) _)
    (TimeResolvent.integrate (fun i j ℓ => kernel F s ℓ (x i-x j) / ℓ)
      a (fun i j => (kernel_partition hs hm hF _).1.mono_set hA) ?_)
  have hmono := Measure.restrict_mono hA (le_refl (volume : Measure ℝ))
  filter_upwards [ae_mono hmono (kernel_positive_ae hs hm hF),
    ae_mono hmono (ae_restrict_mem measurableSet_Ioi)] with ℓ hℓ hp
  simp only [← mul_div_assoc,← Finset.sum_div]
  exact div_nonneg (hℓ n x a) (le_of_lt hp)

theorem fluctuation_positive (hs : s ∈ Ioo (3/4:ℝ) 1) (hm : Measurable F)
    (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (Δ : ℝ) (hL : 1 ≤ L) (k n : ℕ)
    (x : Fin n → Site) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * fluctuation F s Δ L k (x i-x j) :=
  block_positive hs hm hF Δ hL k
    (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (lower_nonneg hL k))) n x a

theorem covariance_positive (hs : s ∈ Ioo (3/4:ℝ) 1) (hm : Measurable F)
    (hF : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (Δ : ℝ) (hL : 1 ≤ L) (k n : ℕ)
    (x : Fin n → Site) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * covariance F s Δ L k (x i-x j) :=
  block_positive hs hm hF Δ hL k (Ioi_subset_Ioi (lower_nonneg hL k)) n x a

end
end ConformalQFT.Lattice.Shell
