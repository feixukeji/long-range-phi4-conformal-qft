import ConformalQFT.WightmanScalar
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! Boundary limits in a Banach space. A finite Taylor correction
cancels the singular derivatives except for one bounded last term.
Descending through the powers of the height removes the correction. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick.Jet
noncomputable section
set_option maxHeartbeats 1100000
variable {X H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {F : X → ℝ → H} {D : X → X} {p : ℕ} {B : X → ℝ}

def coeff (j : ℕ) (t : ℝ) := (-t)^j / j.factorial

lemma coeff_deriv (j : ℕ) (t : ℝ) : HasDerivAt (coeff (j+1)) (-coeff j t) t := by
  have h := (((hasDerivAt_id' t).neg.pow (j+1)).div_const ((j+1).factorial:ℝ))
  unfold coeff
  convert! h using 1
  simp only [Pi.neg_apply,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  field_simp

lemma coeff_norm {t : ℝ} (ht : 0 < t) (j : ℕ) : ‖coeff j t‖ ≤ t^j := by
  rw [coeff,norm_div,norm_pow,norm_neg,Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)

def correct (D : X → X) (F : X → ℝ → H) (p : ℕ) (x : X) (t : ℝ) :=
  ∑ j ∈ Finset.range (p+1), coeff j t • F (D^[j] x) t

omit [CompleteSpace H] in
lemma correct_split (D : X → X) (F : X → ℝ → H) (p : ℕ) (x : X) (t : ℝ) :
    correct D F p x t = F x t + ∑ j ∈ Finset.range p, coeff (j+1) t • F (D^[j+1] x) t := by
  rw [correct,Finset.sum_range_succ',add_comm]
  simp [coeff]

variable (hd : ∀ x t, t ∈ Ioc (0:ℝ) 1 → HasDerivAt (F x) (F (D x) t) t)
    (hb : ∀ x t, t ∈ Ioc (0:ℝ) 1 → t^p * ‖F x t‖ ≤ B x)

include hd in
omit [CompleteSpace H] in
lemma correct_deriv (x : X) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (j : ℕ) :
    HasDerivAt (correct D F j x) (coeff j t • F (D^[j+1] x) t) t := by
  induction j with
  | zero =>
    rw [show correct D F 0 x = F x by funext u; simp [correct,coeff]]
    simpa [coeff] using hd x t ht
  | succ j ih =>
    have h := ih.add ((coeff_deriv j t).smul (hd (D^[j+1] x) t ht))
    rw [neg_smul,← add_assoc,add_right_comm,add_neg_cancel,zero_add,
      ← Function.iterate_succ_apply' D (j+1) x] at h
    rw [show correct D F (j+1) x = correct D F j x + coeff (j+1) • F (D^[j+1] x) by
      funext u; rw [correct,Finset.sum_range_succ]; rfl]
    exact h

lemma near : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 :=
  Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one))

lemma bounded_derivative {f : ℝ → H} {C : ℝ}
    (h : ∀ t ∈ Ioc (0:ℝ) 1, DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ C) :
    ∃ a, Tendsto f (𝓝[>] 0) (𝓝 a) ∧ ‖a-f 1‖ ≤ C := by
  have hl {t s} (ht : t ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1) :=
    (convex_Ioc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (f := f) (fun u hu => (h u hu).1) (fun u hu => (h u hu).2) hs ht
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (s := Ioi (0:ℝ)) tendsto_id
  have hf : Cauchy (map f (𝓝[>] 0)) := by
    rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
    refine ⟨inferInstance,?_⟩
    have hn := (((ht.comp tendsto_fst).sub (ht.comp tendsto_snd)).norm).const_mul C
    simp only [sub_self,norm_zero,mul_zero] at hn
    refine squeeze_zero_norm' ?_ hn
    filter_upwards [tendsto_fst.eventually near,tendsto_snd.eventually near] with a h₁ h₂
    exact hl h₁ h₂
  obtain ⟨a,ha⟩ := cauchy_map_iff_exists_tendsto.mp hf
  refine ⟨a,ha,?_⟩
  have h₁ := ((ht.sub_const 1).norm).const_mul C
  simp only [zero_sub,norm_neg,norm_one,mul_one] at h₁
  exact le_of_tendsto_of_tendsto ((ha.sub_const _).norm) h₁
    (near.mono fun _ ht => hl ht (right_mem_Ioc.mpr zero_lt_one))

include hd hb in
lemma correct_limit (x : X) :
    ∃ a, Tendsto (correct D F p x) (𝓝[>] 0) (𝓝 a) ∧
      ‖a-correct D F p x 1‖ ≤ B (D^[p+1] x) := by
  refine bounded_derivative fun t ht => ?_
  have h := correct_deriv hd x ht p
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv,norm_smul]
  exact (mul_le_mul_of_nonneg_right (coeff_norm ht.1 _) (norm_nonneg _)).trans (hb _ _ ht)

omit [CompleteSpace H] in
private lemma remove_term (D : X → X) (F : X → ℝ → H) {k : ℕ}
    (hk : ∀ x, Tendsto (fun t : ℝ => t^(k+1) • F x t) (𝓝[>] 0) (𝓝 0))
    (x : X) (j : ℕ) :
    Tendsto (fun t : ℝ => t^k • coeff (j+1) t • F (D^[j+1] x) t) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => -((-t)^j / ((j+1).factorial:ℝ))) := by fun_prop
  have ht := (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.smul (hk (D^[j+1] x))
  rw [smul_zero] at ht
  refine ht.congr fun t => ?_
  rw [smul_smul,smul_smul,coeff]
  congr 1
  ring

include hd hb in
lemma scaled_limit (k : ℕ) (hk : k ≤ p) (x : X) :
    Tendsto (fun t : ℝ => t^(p-k+1) • F x t) (𝓝[>] 0) (𝓝 0) := by
  induction k generalizing x with
  | zero =>
    have ht : Tendsto (fun t : ℝ => t*B x) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (0:ℝ)).mul_const (B x)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [near] with t ht
    rw [norm_smul,norm_pow,Real.norm_of_nonneg ht.1.le,Nat.sub_zero,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb _ _ ht) ht.1.le
  | succ k ih =>
    let l := p-(k+1)+1
    have hh (y) : Tendsto (fun t : ℝ => t^(l+1) • F y t) (𝓝[>] 0) (𝓝 0) := by
      rw [show l = p-k by unfold l; omega]
      exact ih (by omega) y
    have ht : Tendsto (fun t : ℝ => t^l) (𝓝[>] 0) (𝓝 0) := by
      simpa [l] using ((continuous_id.tendsto (0:ℝ)).pow l).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨a,ha,_⟩ := correct_limit hd hb x
    have hsum := tendsto_finsetSum (Finset.range p) (fun j _ => remove_term D F hh x j)
    have hlim := (ht.smul ha).sub hsum
    simp only [zero_smul,Finset.sum_const_zero,sub_zero] at hlim
    refine hlim.congr fun t => ?_
    rw [correct_split,smul_add,Finset.smul_sum,add_sub_cancel_right]

include hd hb in
lemma boundary (x : X) :
    ∃ a, Tendsto (F x) (𝓝[>] 0) (𝓝 a) ∧ ‖a-correct D F p x 1‖ ≤ B (D^[p+1] x) := by
  obtain ⟨a,ha,hb'⟩ := correct_limit hd hb x
  have hh (y) : Tendsto (fun t : ℝ => t^(0+1) • F y t) (𝓝[>] 0) (𝓝 0) := by
    simpa using scaled_limit hd hb p le_rfl y
  have hsum := tendsto_finsetSum (Finset.range p) (fun j _ => remove_term D F hh x j)
  simp only [pow_zero,one_smul,Finset.sum_const_zero] at hsum
  have hlim := ha.sub hsum
  rw [sub_zero] at hlim
  exact ⟨a,hlim.congr fun t => by rw [correct_split,add_sub_cancel_right],hb'⟩

end
end ConformalQFT.Spacetime.Wick.Jet
