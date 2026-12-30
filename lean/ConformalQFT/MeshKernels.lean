import ConformalQFT.ShellDiagonal
import ConformalPhi4.BMSKernel

/-! The mesh correction kernels, with the diagonal retained. In the
integer coordinates of a fixed displacement the transported differences
telescope exactly, including at the origin. -/
open MeasureTheory Set Filter Topology
open scoped SchwartzMap Real FourierTransform
namespace ConformalQFT.Lattice.Mesh
open ConformalPhi4 Shell
noncomputable section
set_option maxHeartbeats 1300000

def spacing (L : ℝ) (k : ℕ) := (L^k)⁻¹
def cutRadius (d : ℝ) (z : Site) := max ‖d • embed z‖ d

def added (F : ℝ → ℝ) (s L : ℝ) (k j : ℕ) (z : Site) :=
  let Δ := (3-2*s)/2
  (L^(2*Δ) * covariance F s Δ L k z)^j - (covariance F s Δ L (k+1) z)^j

def accumulated (F : ℝ → ℝ) (s L : ℝ) (k j : ℕ) (z : Site) :=
  let Δ := (3-2*s)/2
  ((L^k)^(2*Δ) * covariance F s Δ L 0 z)^j - (covariance F s Δ L k z)^j

lemma embed_le (z : Site) : ‖embed z‖ ≤ (distance z:ℝ) := by
  have h (i : Fin 3) : ‖embed z i‖ = ((z i).natAbs:ℝ) := by
    change |(z i:ℝ)| = _
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,distance,Nat.cast_sum]
  simpa only [h] using (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => ‖embed z i‖) (fun _ _ => norm_nonneg _))

lemma scale_cut {d L : ℝ} (hL : 0 < L) (z : Site) :
    cutRadius (d/L) z = cutRadius d z / L := by
  rw [cutRadius,cutRadius,div_eq_inv_mul,← smul_smul,norm_smul_of_nonneg (by positivity),
    ← mul_max_of_nonneg _ _ (by positivity : 0 ≤ L⁻¹), div_eq_inv_mul]

lemma kernel_gain {d L ε : ℝ} (hd : 0 < d) (hL : 1 ≤ L) (he : 0 ≤ ε)
    (p : Fin 3) (z : Site) (v : ℝ) :
    cutRadius (d/L) z ^ BMS.kernelExponent p *
        |L^(2*((p.val:ℝ)+1)*dim ε) * v| ≤
      L^(-(1/4):ℝ) * (cutRadius d z ^ BMS.kernelExponent p * |v|) := by
  have hl := zero_lt_one.trans_le hL
  have hr : 0 < cutRadius d z := hd.trans_le (le_max_right ..)
  rw [scale_cut hl,Real.div_rpow hr.le hl.le,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hl _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (BMS.kernelScaleFactor_le p he hL)
    (by positivity : 0 ≤ cutRadius d z ^ BMS.kernelExponent p * |v|))
  rw [Real.rpow_sub hl,dim]
  exact le_of_eq (by ring)

@[simp] lemma accumulated_zero (F : ℝ → ℝ) (s L : ℝ) (j : ℕ) (z : Site) :
    accumulated F s L 0 j z = 0 := by simp [accumulated]

lemma recurrence (F : ℝ → ℝ) (s : ℝ) {L : ℝ} (hL : 1 ≤ L) (k j : ℕ) (z : Site) :
    accumulated F s L (k+1) j z = L^((3-2*s)*j) * accumulated F s L k j z +
      added F s L k j z := by
  have hp := zero_le_one.trans hL
  simp only [accumulated,added,show 2*((3-2*s)/2) = 3-2*s by ring,
    Real.rpow_mul_natCast hp,pow_succ' L k,Real.mul_rpow hp (pow_nonneg hp k),mul_pow]
  ring

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} {s L : ℝ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*Real.pi)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

include hB hF hn in
theorem added_support (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 ≤ L) (k j : ℕ)
    {z : Site} (hz : 1/32 < ‖spacing L (k+1) • embed z‖) : added F s L k j z = 0 := by
  have hl := zero_lt_one.trans_le hL
  have hp := pow_pos hl (k+1)
  have h : L^(k+1)/32 < distance z := by
    rw [spacing,norm_smul_of_nonneg (by positivity),lt_inv_mul_iff₀ hp] at hz
    exact lt_of_eq_of_lt (by ring) (hz.trans_le (embed_le z))
  let Δ := (3-2*s)/2
  have hs' : s ∈ Ioo (3/4:ℝ) 1 := ⟨hs.1,by linarith [hs.2]⟩
  have hv := Shell.split hs' F.continuous.measurable hn Δ hL k z
  rw [fluctuation_range hB hF ⟨by linarith [hs.1],hs'.2⟩ Δ hL k z h,zero_add] at hv
  change (L^(2*Δ) * covariance F s Δ L k z)^j - (covariance F s Δ L (k+1) z)^j = 0
  rw [hv,← mul_assoc,← Real.rpow_add hl,neg_mul,add_neg_cancel,Real.rpow_zero,one_mul,sub_self]

include hB hF hn in
theorem accumulated_support (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 ≤ L) (k j : ℕ)
    {z : Site} (hz : 1/32 < ‖spacing L k • embed z‖) : accumulated F s L k j z = 0 := by
  induction k with
  | zero => exact accumulated_zero ..
  | succ k ih =>
    rw [recurrence F s hL,added_support hB hF hn hs hL k j hz,ih,mul_zero,add_zero]
    have hl := zero_lt_one.trans_le hL
    refine hz.trans_le ?_
    rw [spacing,spacing,norm_smul_of_nonneg (by positivity),norm_smul_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hL (by omega))) (norm_nonneg _)

private lemma compare_power {q C a b A D : ℝ} (hC : 0 < C) (hq : 0 ≤ q)
    (ha : |a| ≤ C*A^(-q)) (hb : |b| ≤ C*D^(-q))
    (R : ℝ) (hR : 0 < R) (hRA : R ≤ A) (hRD : R ≤ D) (j : ℕ) :
    |a^j - b^j| ≤ (C^j+C^j) * R^(-(q*j)) := by
  rw [add_mul,← neg_mul,Real.rpow_mul_natCast hR.le,← mul_pow]
  refine (abs_sub _ _).trans ?_
  rw [abs_pow,abs_pow]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (ha.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR hRA (neg_nonpos.mpr hq)) hC.le)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (hb.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR hRD (neg_nonpos.mpr hq)) hC.le)) _)

private lemma scaled_le {C q r a H : ℝ} (hH : 0 < H) (hr : 0 < r)
    (h : |a| ≤ C * r^(-q)) : |H^q * a| ≤ C * (r/H)^(-q) := by
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hH _),Real.div_rpow hr.le hH.le,
    Real.rpow_neg hH.le,div_inv_eq_mul]
  exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hH.le _)).trans_eq (by ring)

include hB hF hn in
lemma power_bounds (j : ℕ) : ∃ K > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ),
    ∀ k : ℕ, ∀ z : Site,
    let q := (3-2*s)*j
    |added F s L k j z| ≤ K * (max ‖spacing L (k+1) • embed z‖ L⁻¹)^(-q) ∧
    |accumulated F s L k j z| ≤ K * (cutRadius (spacing L k) z)^(-q) := by
  obtain ⟨C,hC,h⟩ := spatial_decay hB hF hn
  refine ⟨C^j+C^j,by positivity,fun s hs L hL k z => ?_⟩
  let q := 3-2*s
  let a (l : ℕ) := covariance F s (q/2) L l z
  let R (l : ℕ) := 1+(distance z:ℝ)/L^l
  have hl := zero_lt_one.trans_le hL
  have hq : 0 ≤ q := by unfold q; linarith [hs.2]
  have hr (l) : 0 < R l := by unfold R; positivity
  have hcov (l) : |a l| ≤ C * R l ^ (-q) := by
    have hu := h s hs L hL l z
    dsimp only at hu
    rw [show -2*((3-2*s)/2) = -q by unfold q; ring] at hu
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hu
  have hi (l) : ‖spacing L l • embed z‖ ≤ (distance z:ℝ) / L^l := by
    rw [spacing,norm_smul_of_nonneg (by positivity),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (embed_le z) (by positivity)
  simp only [added,accumulated,show 2*((3-2*s)/2) = q by unfold q; ring]
  constructor
  · refine compare_power hC hq
      (scaled_le hl (hr k) (hcov k)) (hcov _) _ (by positivity) ?_ ?_ j
    · rw [show R k / L = L⁻¹ + distance z / L^(k+1) by
        unfold R; rw [add_div,one_div,div_div,pow_succ]]
      exact max_le ((hi _).trans (le_add_of_nonneg_left (by positivity)))
        (le_add_of_nonneg_right (by positivity))
    · exact max_le ((hi _).trans (le_add_of_nonneg_left zero_le_one))
        ((inv_le_one_of_one_le₀ hL).trans (le_add_of_nonneg_right (by positivity)))
  · have hk : 0 < spacing L k := by unfold spacing; positivity
    refine compare_power hC hq
      (scaled_le (pow_pos hl k) (hr 0) (hcov 0)) (hcov _) _
      (hk.trans_le (le_max_right ..)) ?_ ?_ j
    · simp only [R,pow_zero,div_one,add_div,one_div]
      exact max_le ((hi _).trans (le_add_of_nonneg_left hk.le))
        (le_add_of_nonneg_right (by positivity))
    · exact max_le ((hi _).trans (le_add_of_nonneg_left zero_le_one))
        ((inv_le_one_of_one_le₀ (one_le_pow₀ hL)).trans (le_add_of_nonneg_right (by positivity)))

end
end ConformalQFT.Lattice.Mesh
