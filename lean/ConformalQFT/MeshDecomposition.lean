import ConformalQFT.MeshPeriod
import ConformalQFT.MeshTerminal
import ConformalQFT.MeshMatrix
import ConformalQFT.ShellPolynomial

/-! The signed finite-volume split. The short shells are periodized in
the original integer coordinates. The last term is computed on the
shifted grid, including its Jacobian and field rescaling. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Shell
open scoped Real FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000

def bandIntegral (F : ℝ → ℝ) (s : ℝ) (A : Set ℝ) (p : R3) :=
  ∫ r in A, multiplier F s r p / r

def residual (F : ℝ → ℝ) (s L : ℝ) (N k : ℕ) :=
  discrete N (bandIntegral F s (Ioi (lower L k)))

def twistedStep (F : ℝ → ℝ) (s L : ℝ) (N k : ℕ) :=
  period N (fluctuation F s ((3-2*s)/2) L k)

def lastCov (F : ℝ → ℝ) (s : ℝ) (q H : ℕ) (z : Site) :=
  ∑ k ∈ cube ((q*H)/2), terminal F s q H k * harmonic z (momentum (q*H) k)

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(R4,ℝ)} {s L : ℝ} {N k : ℕ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hs : s ∈ Ioo (3/4:ℝ) 1) (hL : 1 ≤ L) (hN : Odd N)

private lemma truncation {r : ℝ} (hr : r ≤ N) (hr' : 0 ≤ r) : ⌊r/32⌋₊ ≤ N/2 := by
  have h := Nat.floor_le (show (0:ℝ) ≤ r/32 by positivity)
  have ht : (2:ℝ)*⌊r/32⌋₊ ≤ N := by linarith
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm]; exact_mod_cast ht)

private lemma outside_cube {r : ℝ} (hr : r ≤ N) (hr' : 0 ≤ r) {z : Site}
    (hz : z ∉ cube (N/2)) : r/32 < distance z := by
  rw [← Nat.floor_lt (by positivity : (0:ℝ) ≤ r/32)]
  by_contra! hh
  have h := hh.trans (truncation hr hr')
  apply hz
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hi : (z i).natAbs ≤ distance z :=
    Finset.single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

include hB hF hn hs hL in
lemma step_polynomial (hbox : L^(k+1) ≤ N) (p : R3) :
    let q := 3-2*s
    (L^k)^q * bandIntegral F s (Ioc (lower L k) (L^(k+1))) p =
      ∑ z ∈ cube (N/2), fluctuation F s (q/2) L k z * harmonic z p := by
  intro q
  let A := Ioc (lower L k) (L^(k+1))
  have hd : A ⊆ Ioi 0 := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (lower_nonneg hL k))
  have hi (z : Site) : IntegrableOn (fun r => kernel F s r z / r * harmonic z p) A :=
    Integrable.mul_const ((kernel_partition hs F.continuous.measurable hn z).1.mono_set hd) _
  have he : bandIntegral F s A p =
      ∫ r in A, ∑ z ∈ cube (N/2), kernel F s r z / r * harmonic z p := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hp : 0 < r := hd hr
    rw [multiplier_polynomial hB hF ⟨by linarith [hs.1],hs.2⟩ hp
      (truncation (hr.2.trans hbox) hp.le),Finset.sum_div]
    simp only [div_mul_eq_mul_div]
  rw [he,integral_finsetSum _ fun z _ => hi z,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_mul_const,fluctuation,block,show 2*(q/2) = q by ring,mul_assoc]

include hB hF hs hL in
lemma step_support (hbox : L^(k+1) ≤ N) (z : Site) (hz : z ∉ cube (N/2)) :
    fluctuation F s ((3-2*s)/2) L k z = 0 :=
  fluctuation_range hB hF ⟨by linarith [hs.1],hs.2⟩ _ hL _ _
    (outside_cube hbox (zero_le_one.trans (one_le_pow₀ hL)) hz)

include hB hF hn hs hL hN in
theorem twistedStep_eq (hbox : L^(k+1) ≤ N) (z : Site) :
    twistedStep F s L N k z = (L^k)^(3-2*s) *
      discrete N (bandIntegral F s (Ioc (lower L k) (L^(k+1)))) z := by
  have h := discrete_period hN
    (block_even F s ((3-2*s)/2) L k (Ioc (lower L k) (L^(k+1))))
    (step_support hB hF hs hL hbox) (f := fun p => (L^k)^(3-2*s) *
      bandIntegral F s (Ioc (lower L k) (L^(k+1))) p)
    (step_polynomial hB hF hn hs hL hbox) z
  refine h.symm.trans ?_
  simp only [discrete,mul_assoc,← Finset.mul_sum,mul_div_assoc]

include hB hF hs hL hN in
theorem twistedStep_local (hbox : L^(k+1) ≤ N) {z : Site} (hz : z ∈ cube (N/2)) :
    twistedStep F s L N k z = fluctuation F s ((3-2*s)/2) L k z :=
  period_local hN (step_support hB hF hs hL hbox) hz

include hn hs hN in
theorem residual_zero (L : ℝ) (z : Site) :
    residual F s L N 0 z = discrete N (fun p => (symbol p)^(-s)) z := by
  unfold residual discrete
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := (decomposition ⟨by linarith [hs.1],hs.2⟩ F.continuous.measurable hn _
    (momentum_mem hN hi).2.2).2.2
  simp only [bandIntegral,lower,if_true,he]

include hB hF hn hs hL hN in
theorem residual_step (hbox : L^(k+1) ≤ N) (z : Site) :
    residual F s L N k z =
      (L^k)^(-(3-2*s)) * twistedStep F s L N k z + residual F s L N (k+1) z := by
  have hl := pow_pos (zero_lt_one.trans_le hL) k
  rw [twistedStep_eq hB hF hn hs hL hN hbox,← mul_assoc,← Real.rpow_add hl,
    neg_add_cancel,Real.rpow_zero,one_mul]
  unfold residual discrete
  rw [← add_div,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hp := (momentum_mem hN hi).2.2
  have ht := (decomposition ⟨by linarith [hs.1],hs.2⟩ F.continuous.measurable hn _ hp).2.1
  have ha := Ioi_subset_Ioi (lower_nonneg hL k)
  rw [← add_mul,bandIntegral,bandIntegral,bandIntegral,
    show lower L (k+1) = L^(k+1) by simp [lower],
    ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (ht.mono_set (Ioc_subset_Ioi_self.trans ha))
      (ht.mono_set (Ioi_subset_Ioi (zero_le_one.trans (one_le_pow₀ hL)))),
    Ioc_union_Ioi_eq_Ioi (lower_le hL k)]

lemma residual_last (F : ℝ → ℝ) (s : ℝ) {l : ℕ} (hl : 0 < l) (q J : ℕ)
    (hJ : J ≠ 0) (z : Site) :
    residual F s l (q*l^J) J z = ((l:ℝ)^J)^(-(3-2*s)) * lastCov F s q (l^J) z := by
  have hp : (0:ℝ) < (l:ℝ)^J := pow_pos (by exact_mod_cast hl) _
  unfold residual discrete lastCov
  rw [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bandIntegral,lower,if_neg hJ,terminal,Nat.cast_mul,Nat.cast_pow,
    mul_pow,← Real.rpow_neg hp.le,div_eq_mul_inv,mul_inv]
  rw [show ((l:ℝ)^J)^(-(3-2*s)) = (((l:ℝ)^J)⁻¹)^3 * ((l:ℝ)^J)^(2*s) by
    rw [← Real.rpow_neg_one,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    push_cast; congr 1; ring]
  rw [Real.rpow_neg hp.le (2*s)]
  have ht := (Real.rpow_pos_of_pos hp (2*s)).ne'
  rw [inv_pow,inv_pow]
  field_simp

include hB hF hn hs in
theorem twisted_split {l q : ℕ} (hl : Odd l) (hq : Odd q) (J : ℕ) (hJ : J ≠ 0) (z : Site) :
    let N := q*l^J
    discrete N (fun p => (symbol p)^(-s)) z =
      (∑ k ∈ Finset.range J, ((l:ℝ)^k)^(-(3-2*s)) * twistedStep F s l N k z) +
        ((l:ℝ)^J)^(-(3-2*s)) * lastCov F s q (l^J) z := by
  intro N
  have ho : Odd N := hq.mul (hl.pow)
  have h₁ : (1:ℝ) ≤ l := by exact_mod_cast hl.pos
  have he (k) (hk : k ∈ Finset.range J) :
      ((l:ℝ)^k)^(-(3-2*s)) * twistedStep F s l N k z =
        residual F s l N k z - residual F s l N (k+1) z := by
    have hb : (l:ℝ)^(k+1) ≤ N := by
      exact_mod_cast (Nat.pow_le_pow_right hl.pos (Finset.mem_range.mp hk)).trans
        (Nat.le_mul_of_pos_left _ hq.pos)
    rw [residual_step hB hF hn hs h₁ ho hb,add_sub_cancel_right]
  rw [Finset.sum_congr rfl he,Finset.sum_range_sub',residual_zero hn hs ho,
    residual_last _ _ hl.pos _ _ hJ,sub_add_cancel]

end
end ConformalQFT.Lattice.Mesh
