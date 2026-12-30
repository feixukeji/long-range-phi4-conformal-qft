import ConformalQFT.LatticeDefinitions
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Lagrange

/-! Smooth cardinal interpolation on the integer line with exact reproduction
through degree twenty. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set
open scoped SchwartzMap ContDiff
noncomputable section

namespace Cardinal

/-- A telescoping smooth partition. The weight vanishes at both endpoints. -/
private def window (t : ℝ) := Real.smoothTransition (t+1) - Real.smoothTransition t

private lemma window_zero {t : ℝ} (ht : 1 ≤ |t|) : window t = 0 := by
  unfold window
  rcases le_abs.mp ht with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h, sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

private lemma window_int (z : ℤ) : window z = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · simp [hz, window]
  rw [if_neg hz]
  apply window_zero
  exact_mod_cast (show (1:ℤ) ≤ |z| by rw [le_abs]; omega)

private def centers (t : ℝ) : Finset ℤ := {⌊t⌋, ⌊t⌋ + 1}

private lemma window_sum (t : ℝ) : ∑ k ∈ centers t, window (t-k) = 1 := by
  have hl := Int.floor_le t
  have hu := Int.lt_floor_add_one t
  rw [centers, Finset.sum_pair (by omega : ⌊t⌋ ≠ ⌊t⌋ + 1)]
  unfold window
  rw [Int.cast_add, Int.cast_one, show t - ((⌊t⌋:ℝ) + 1) + 1 = t - ⌊t⌋ by ring,
    Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := t - ((⌊t⌋:ℝ) + 1)) (by linarith)]
  ring

private lemma window_outside (t : ℝ) (k : ℤ) (hk : k ∉ centers t) : window (t-k) = 0 := by
  simp only [centers, Finset.mem_insert, Finset.mem_singleton] at hk
  apply window_zero
  rcases (show k+1 ≤ ⌊t⌋ ∨ ⌊t⌋+2 ≤ k by omega) with h | h
  · have h' : (k:ℝ)+1 ≤ ⌊t⌋ := by exact_mod_cast h
    exact le_abs.mpr (Or.inl (by linarith [Int.floor_le t]))
  · have h' : (⌊t⌋:ℝ)+2 ≤ k := by exact_mod_cast h
    exact le_abs.mpr (Or.inr (by linarith [Int.lt_floor_add_one t]))

open Polynomial

private def nodes : Finset ℤ := Finset.Icc (-10) 10

private def base (j : ℤ) := Lagrange.basis nodes (fun k => (k:ℝ)) j

private lemma node_inj : InjOn (fun k : ℤ => (k:ℝ)) nodes :=
  Int.cast_injective.injOn

private lemma interpolate {n : ℕ} (hn : n ≤ 20) (t : ℝ) (k : ℤ) :
    ∑ j ∈ nodes, (base j).eval (t-k) * ((k:ℝ)+j)^n = t^n := by
  let Q : ℝ[X] := (X + C (k:ℝ))^n
  have hd : Q.degree < nodes.card := by
    refine degree_le_natDegree.trans_lt ?_
    have hcard : nodes.card = 21 := by rw [nodes, Int.card_Icc]; omega
    have hlt : Q.natDegree < nodes.card := by
      rw [hcard, show Q = (X + C (k:ℝ))^n from rfl, natDegree_pow, natDegree_X_add_C, mul_one]
      omega
    exact_mod_cast hlt
  have h := congrArg (fun P : ℝ[X] => P.eval (t-k)) (Lagrange.eq_interpolate node_inj hd)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Q, eval_pow,
    eval_add, eval_X, sub_add_cancel] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h.symm
  rw [add_comm (k:ℝ), mul_comm]
  rfl

private def rawKernel (t : ℝ) :=
  ∑ j ∈ nodes, window (t+j) * (base j).eval (t+j)

private lemma smooth : ContDiff ℝ ∞ rawKernel := by
  refine ContDiff.sum fun j _ => ?_
  have hw : ContDiff ℝ ∞ window :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      Real.smoothTransition.contDiff
  have hb : ContDiff ℝ ∞ (fun x : ℝ => (base j).eval x) := by
    simpa using (base j).contDiff_aeval (𝕜 := ℝ) ∞
  exact (hw.mul hb).comp (contDiff_id.add contDiff_const)

private lemma support (t : ℝ) (ht : 11 ≤ |t|) : rawKernel t = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : |(j:ℝ)| ≤ 10 := by
    exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hj) : |j| ≤ (10:ℤ))
  have h : 1 ≤ |t + j| := by
    have := abs_sub (t + j) (j:ℝ)
    rw [add_sub_cancel_right] at this
    linarith
  rw [window_zero h, zero_mul]

private lemma cardinal (z : ℤ) : rawKernel z = if z = 0 then 1 else 0 := by
  have h0 : (0:ℤ) ∈ nodes := by simp [nodes]
  have hb : (base 0).eval 0 = 1 := by
    simpa only [base, Int.cast_zero] using Lagrange.eval_basis_self node_inj h0
  unfold rawKernel
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · rw [Int.cast_zero, add_zero, window_int]
    split <;> simp_all
  · intro j _ hj
    rw [← Int.cast_add, window_int]
    split
    · next he =>
      have h : (base j).eval 0 = 0 := by
        simpa only [base, Int.cast_zero] using
          Lagrange.eval_basis_of_ne (v := fun k : ℤ => (k:ℝ)) hj h0
      rw [he, Int.cast_zero, h, mul_zero]
    · rw [zero_mul]

private lemma reproduce {n : ℕ} (hn : n ≤ 20) (t : ℝ) :
    HasSum (fun z : ℤ => rawKernel (t-z) * (z:ℝ)^n) (t^n) := by
  let G (j k : ℤ) := window (t-k) * (base j).eval (t-k) * ((k:ℝ)+j)^n
  have hG (j : ℤ) : HasSum (G j) (∑ k ∈ centers t, G j k) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    unfold G
    rw [window_outside t k hk, zero_mul, zero_mul]
  have hs (j : ℤ) : HasSum (fun z : ℤ =>
      window (t-z+j) * (base j).eval (t-z+j) * (z:ℝ)^n) (∑ k ∈ centers t, G j k) := by
    refine ((Equiv.subRight j).hasSum_iff.mpr (hG j)).congr_fun fun z => ?_
    change _ = G j (z-j)
    unfold G
    rw [Int.cast_sub, sub_add_cancel, show t - ((z:ℝ) - j) = t-z+j by ring]
  have he : ∑ j ∈ nodes, ∑ k ∈ centers t, G j k = t^n := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ k ∈ centers t, window (t-k) * t^n := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [G, mul_assoc, ← Finset.mul_sum, interpolate hn]
      _ = _ := by rw [← Finset.sum_mul, window_sum, one_mul]
  have h := hasSum_sum (s := nodes) (fun j _ => hs j)
  rw [he] at h
  exact h.congr_fun fun z => by rw [rawKernel, Finset.sum_mul]

private def symKernel (t : ℝ) := (rawKernel t + rawKernel (-t)) / 2

private lemma sym_reproduce {n : ℕ} (hn : n ≤ 20) (t : ℝ) :
    HasSum (fun z : ℤ => symKernel (t-z) * (z:ℝ)^n) (t^n) := by
  have hm := ((Equiv.neg ℤ).hasSum_iff.mpr (reproduce hn (-t))).mul_right ((-1:ℝ)^n)
  have h := ((reproduce hn t).add hm).mul_right (1/2:ℝ)
  rw [← mul_pow, neg_mul_neg, mul_one, show (t^n+t^n)*(1/2:ℝ) = t^n by ring] at h
  refine h.congr_fun fun z => ?_
  change _ = (rawKernel (t-z) * (z:ℝ)^n + rawKernel (-t - ↑(-z)) * (↑(-z):ℝ)^n * (-1)^n) * (1/2)
  rw [Int.cast_neg, mul_assoc (rawKernel (-t - -(z:ℝ))), ← mul_pow, neg_mul_neg, mul_one,
    show -t - -(z:ℝ) = -(t-z) by ring, symKernel]
  ring

end Cardinal

open ConformalQFT.Lattice.Mesh.Cardinal

/-- A smooth even cardinal kernel using only integer samples at distance
strictly less than eleven, exact on all monomials of degree at most twenty. -/
theorem cardinal_exists : ∃ K : 𝓢(ℝ,ℝ), (∀ t : ℝ, 11 ≤ |t| → K t = 0) ∧
    (∀ t, K (-t) = K t) ∧ (∀ z : ℤ, K z = if z = 0 then 1 else 0) ∧
    ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n) := by
  have hs (t : ℝ) (ht : 11 ≤ |t|) : symKernel t = 0 := by
    rw [symKernel, support t ht, support (-t) (by rwa [abs_neg]), add_zero, zero_div]
  have hc : HasCompactSupport symKernel := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-11:ℝ)) (b := 11)) fun t ht => hs t ?_
    exact le_of_not_ge fun h => ht (abs_le.mp h)
  have hd : ContDiff ℝ ∞ symKernel :=
    (smooth.add (smooth.comp contDiff_id.neg)).div_const _
  refine ⟨hc.toSchwartzMap hd, hs, fun t => ?_, fun z => ?_, fun _ hn => sym_reproduce hn⟩
  · change symKernel (-t) = symKernel t
    rw [symKernel, symKernel, neg_neg, add_comm]
  · change symKernel z = _
    rw [symKernel, ← Int.cast_neg, cardinal, cardinal]
    simp only [neg_eq_zero]
    ring

end
end ConformalQFT.Lattice.Mesh
