import ConformalQFT.MeshPairs
import ConformalQFT.MeshReference

/-! The three weighted kernels in mesh coordinates. Transport changes
the mesh cutoff as well as the amplitude, including on the diagonal. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped FourierTransform SchwartzMap Real

noncomputable def nextKernel (F : ℝ → ℝ) (s L : ℝ) (k : ℕ) : Kernels :=
  fun p z => (added F s L k (p.val+1) z : ℂ)

noncomputable def orbitKernel (F : ℝ → ℝ) (s L : ℝ) (k : ℕ) : Kernels :=
  fun p z => (accumulated F s L k (p.val+1) z : ℂ)

noncomputable def transferKernel (L d : ℝ) (w : Kernels) : Kernels :=
  fun p z => (↑(L^(2*((p.val:ℝ)+1)*d):ℝ):ℂ) * w p z

theorem transfer_control {H L : ℕ} (hH : 0 < H) (hL : 1 ≤ L) {ε A : ℝ} (he : 0 ≤ ε)
    {w : Kernels} (hw : KernelBound H A w) :
    KernelBound (H*L) ((L:ℝ)^(-(1/4):ℝ)*A) (transferKernel L (dim ε) w) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  intro p z
  constructor
  · intro hz
    have hp : point (H*L) z = (L:ℝ)⁻¹ • point H z := by
      rw [point, point, Nat.cast_mul, mul_inv_rev, smul_smul]
    rw [hp, norm_smul_of_nonneg (by positivity)] at hz
    have h := hz.trans (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hl))
    rw [transferKernel, (hw p z).1 h, mul_zero]
  · have h := kernel_gain (by positivity : 0 < (H:ℝ)⁻¹) hl he p z ‖w p z‖
    rw [abs_mul, abs_norm] at h
    rw [radius, Nat.cast_mul, mul_inv_rev, ← div_eq_inv_mul,
      transferKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left (hw p z).2 (by positivity))

/-- On the support, the mesh radius is at most one. The weight exponent
dominates the singular power, even if that power uses a larger cutoff. -/
private lemma control_entry {s d r v K A : ℝ} (p : Fin 3) (z : Site)
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hd : 0 < d) (hd' : d ≤ 1)
    (hr : cutRadius d z ≤ r) (hK : 0 < K) (hA : K ≤ A)
    (hz : 1/32 < ‖d • embed z‖ → v = 0)
    (hv : |v| ≤ K * r^(-((3-2*s)*((p.val+1:ℕ):ℝ)))) :
    (1 ≤ ‖d • embed z‖ → (v:ℂ) = 0) ∧ cutRadius d z ^ kernelExponent p * ‖(v:ℂ)‖ ≤ A := by
  refine ⟨fun h => by rw [hz (by linarith), Complex.ofReal_zero], ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases h : 1/32 < ‖d • embed z‖
  · rw [hz h, abs_zero, mul_zero]
    exact hK.le.trans hA
  have h₀ : 0 < cutRadius d z := hd.trans_le (le_max_right ..)
  have h₁ : cutRadius d z ≤ 1 := max_le (by linarith) hd'
  let q := (3-2*s)*((p.val+1:ℕ):ℝ)
  have hq : 0 ≤ q := mul_nonneg (by linarith [hs.2]) (Nat.cast_nonneg _)
  have hω : q ≤ kernelExponent p := by
    unfold q kernelExponent
    push_cast
    nlinarith [hs.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) p.val) (sub_nonneg.mpr hs.1.le)]
  have hb : |v| ≤ K * (cutRadius d z)^(-q) :=
    hv.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h₀ hr (neg_nonpos.mpr hq))
      hK.le)
  calc
    _ ≤ cutRadius d z ^ q * (K * cutRadius d z ^ (-q)) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_ge h₀ h₁ hω) hb (abs_nonneg _) (by positivity)
    _ = K := by rw [mul_left_comm, ← Real.rpow_add h₀, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ A := hA

private lemma orbit_step (F : ℝ → ℝ) (s : ℝ) {L : ℝ} (hL : 1 ≤ L) (k : ℕ) :
    orbitKernel F s L (k+1) = nextKernel F s L k +
      transferKernel L ((3-2*s)/2) (orbitKernel F s L k) := by
  funext p z
  have he : (3-2*s)*((p.val+1:ℕ):ℝ) = 2*((p.val:ℝ)+1)*((3-2*s)/2) := by
    push_cast
    ring
  simp only [orbitKernel, nextKernel, transferKernel, Pi.add_apply, recurrence F s hL k,
    Complex.ofReal_add, Complex.ofReal_mul, he]
  rw [add_comm]

theorem uniform_control {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    ∃ A > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L : ℕ, 1 ≤ L → ∀ k : ℕ,
    KernelBound (L^(k+1)) A (nextKernel F s L k) ∧ KernelBound (L^k) A (orbitKernel F s L k) ∧
    CovBound (L^k) A (Shell.covariance F s ((3-2*s)/2) L k) ∧
    orbitKernel F s L (k+1) = nextKernel F s L k + transferKernel L ((3-2*s)/2) (orbitKernel F s L k) := by
  choose K hK hpow using fun p : Fin 3 => power_bounds hB hF hn (p.val+1)
  obtain ⟨C, hC, hval⟩ := low_estimates hn
  obtain ⟨D, hD, hdiff⟩ := Shell.wick_difference hn
  let A := (∑ p, K p) + C + D
  have hsum : 0 ≤ ∑ p, K p := Finset.sum_nonneg fun p _ => (hK p).le
  have hA (p : Fin 3) : K p ≤ A := by
    unfold A
    linarith [Finset.single_le_sum (f := K) (fun i _ => (hK i).le) (Finset.mem_univ p)]
  refine ⟨A, by unfold A; positivity, fun s hs L hL k => ?_⟩
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hp := zero_lt_one.trans_le hl
  have hd (n : ℕ) : 0 < spacing L n := by unfold spacing; positivity
  have hd' (n : ℕ) : spacing L n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl)
  refine ⟨?_, ?_, ?_, orbit_step F s hl k⟩
  · intro p z
    simp only [point, radius, Nat.cast_pow, nextKernel]
    have hr : spacing L (k+1) ≤ (L:ℝ)⁻¹ := inv_anti₀ hp (le_self_pow₀ hl (Nat.succ_ne_zero k))
    exact control_entry p z hs (hd (k+1)) (hd' (k+1)) (max_le_max le_rfl hr) (hK p) (hA p)
      (added_support hB hF hn hs hl k _) (hpow p s hs L hl k z).1
  · intro p z
    simp only [point, radius, Nat.cast_pow, orbitKernel]
    exact control_entry p z hs (hd k) (hd' k) le_rfl (hK p) (hA p)
      (accumulated_support hB hF hn hs hl k _) (hpow p s hs L hl k z).2
  · intro z
    rw [point, Nat.cast_pow]
    exact ⟨(hval s hs L hl k z).1.trans (by unfold A; linarith),
      (hdiff s hs L hl k z).trans (mul_le_mul_of_nonneg_right (by unfold A; linarith)
        (sq_nonneg _))⟩

end ConformalQFT.Lattice.Mesh
