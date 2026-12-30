import ConformalQFT.SpinSharpIsing
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A one-parameter version of the differential inequality. A bound at
the far end of the curve controls the initial derivative. -/
namespace ConformalQFT.Lattice.SpinSharp
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 1100000

section Derivative
variable {V : Type} [DecidableEq V] [Fintype V] {J : ℝ → Bonds V} {D : Bonds V} {r : ℝ}

lemma total_deriv (hd : ∀ e, HasDerivAt (fun t => J t e) (D e) r)
    (A : Edges V) (f : Config V → ℝ) :
    HasDerivAt (fun t => total (J t) A f)
      (∑ e ∈ A, D e * total (J r) A (fun p => f p * edge p e)) r := by
  have hw (p : Config V) : HasDerivAt (fun t => wt (J t) A p * f p)
      (∑ e ∈ A, D e * (wt (J r) A p * (f p * edge p e))) r := by
    have h := (HasDerivAt.fun_sum (u := A) (A := fun e t => J t e * edge p e)
      (A' := fun e => D e * edge p e) (fun e _ => (hd e).mul_const _)).exp.mul_const (f p)
    simp only [Real.exp_sum] at h
    rw [mul_sum, sum_mul] at h
    unfold wt
    convert h using 1 <;> try rfl
    exact sum_congr rfl fun e _ => by ring
  unfold total
  simp only [mul_sum]
  rw [sum_comm]
  exact HasDerivAt.fun_sum (A := fun p t => wt (J t) A p * f p) (fun p _ => hw p)

lemma corr_deriv (hd : ∀ e, HasDerivAt (fun t => J t e) (D e) r)
    (A : Edges V) (x g : V) :
    HasDerivAt (fun t => corr (J t) A x g)
      (∑ e ∈ A, D e * response (J r) A x g e.1 e.2) r := by
  have hz : HasDerivAt (fun t => Z (J t) A)
      (∑ e ∈ A, D e * total (J r) A (fun p => edge p e)) r := by
    simpa only [total, Z, mul_one, one_mul] using total_deriv hd A (fun _ => 1)
  have hp := zpos (J r) A
  have h := (total_deriv hd A (fun p => spin p x * spin p g)).div hz hp.ne'
  unfold corr
  convert h using 1 <;> try rfl
  rw [sum_mul, mul_sum, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun e _ => ?_
  unfold response corr edge
  field_simp
end Derivative

section Barrier
open Set

private lemma rises {f : ℝ → ℝ} {r d : ℝ} (hd : HasDerivAt f d r)
    (he : f r = r) (h : 1 < d) : ∀ᶠ t in 𝓝[>] (0:ℝ), r+t < f (r+t) := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds h),
    self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  change 1 < t⁻¹ * (f (r+t) - f r) at ht
  rw [he, lt_inv_mul_iff₀ ht'] at ht
  linarith

theorem slope_bound {I : Type} [Finite I] {f d : I → ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hd : ∀ i r, HasDerivAt (f i) (d i r) r)
    (hz : ∀ i, f i 0 = 0) (hend : ∀ i, f i R < R)
    (hbar : ∀ r ∈ Ioo 0 R, (∀ j, f j r ≤ r) → ∀ i, f i r = r → 1 < d i r)
    (i : I) : d i 0 ≤ 1 := by
  by_contra! h
  let S := ⋃ j, {r | r ≤ f j r}
  have hS : IsClosed S := isClosed_iUnion_of_finite fun j =>
    isClosed_le continuous_id (continuous_iff_continuousAt.mpr fun r => (hd j r).continuousAt)
  obtain ⟨t,ht,ht'⟩ := ((rises (hd i 0) (hz i) h).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 R from Ioc_mem_nhdsGT hR)).exists
  rw [zero_add] at ht
  have htS : t ∈ Icc 0 R ∩ S := ⟨⟨ht'.1.le,ht'.2⟩,Set.mem_iUnion.mpr ⟨i,ht.le⟩⟩
  obtain ⟨r,⟨hr,hmem⟩,hmax⟩ := (isCompact_Icc.inter_right hS).exists_isGreatest ⟨t,htS⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hmem
  change r ≤ f j r at hj
  have hr0 := ht'.1.trans_le (hmax htS)
  have hrR := hr.2.lt_of_ne (fun he => by rw [he] at hj; exact (hend j).not_ge hj)
  have hu (k : I) : ∀ᶠ t in 𝓝[>] (0:ℝ), f k (r+t) < r+t := by
    filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hrR)] with t ht
    by_contra! hn
    exact (lt_add_of_pos_right r ht.1).not_ge (hmax
      ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,Set.mem_iUnion.mpr ⟨k,hn⟩⟩)
  have hle (k : I) : f k r ≤ r := by
    have hl : Tendsto (fun t => r+t) (𝓝[>] (0:ℝ)) (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
    exact le_of_tendsto_of_tendsto ((hd k r).continuousAt.tendsto.comp hl) hl
      ((hu k).mono fun _ a => a.le)
  have he := le_antisymm (hle j) hj
  obtain ⟨a,ha,ha'⟩ := ((rises (hd j r) he (hbar r ⟨hr0,hrR⟩ hle j he)).and (hu j)).exists
  exact ha.not_ge ha'.le

end Barrier
end
end ConformalQFT.Lattice.SpinSharp
