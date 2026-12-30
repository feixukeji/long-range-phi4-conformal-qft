import ConformalQFT.WightmanJet
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Weighted norms on the Schwartz test kernels and continuity of
distributional boundary limits obtained by finite Taylor corrections. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped SchwartzMap
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1300000
variable {n p : ℕ} {C : ℝ}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

def weight (p : ℕ) (x : Sites n) := 1+‖x‖^p
lemma weight_pos (p : ℕ) (x : Sites n) : 0 < weight p x := by unfold weight; positivity

def mass (p : ℕ) (f : Kernel n) := ∫ x, weight p x * ‖f x‖

lemma sites_haar (n : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (Sites n)) := by
  rw [volume_pi]
  infer_instance

attribute [local instance] sites_haar

lemma weight_int (p : ℕ) (f : Kernel n) : Integrable (fun x => weight p x * ‖f x‖) := by
  simpa only [weight,add_mul,one_mul] using! f.integrable.norm.add (f.integrable_pow_mul volume p)

lemma mass_null (p : ℕ) : Tendsto (mass p (n := n)) (𝓝 0) (𝓝 0) := by
  let μ : Measure (Sites n) := volume
  let k := μ.integrablePower
  let c := 2^k * (∫ x : Sites n, (1 + ‖x‖)^(-(k:ℝ)))
  let s (i : ℕ) := SchwartzMap.seminorm ℂ (E := Sites n) (F := ℂ) i 0
  have hs (i : ℕ) : Tendsto (fun f : Kernel n => s i f) (𝓝 0) (𝓝 0) := by
    have h : Continuous (s i) := (schwartz_withSeminorms ℂ (Sites n) ℂ).continuous_seminorm (i,0)
    simpa only [map_zero] using h.tendsto 0
  have hb (i : ℕ) (f : Kernel n) :
      ∫ x, ‖x‖^i * ‖f x‖ ≤ c * (s 0 f + s (i+k) f) := by
    exact integral_pow_mul_le_of_le_of_pow_mul_le (SchwartzMap.norm_le_seminorm ℂ f)
      (fun x => by simpa using SchwartzMap.le_seminorm ℂ (i+k) 0 f x)
  have ht := (((hs 0).add (hs (0+k))).const_mul c).add (((hs 0).add (hs (p+k))).const_mul c)
  simp only [add_zero,mul_zero] at ht
  refine squeeze_zero (fun f => integral_nonneg fun x => mul_nonneg (weight_pos p x).le (norm_nonneg _))
    (fun f => ?_) ht
  unfold mass weight
  simp only [add_mul,one_mul]
  rw [integral_add f.integrable.norm (f.integrable_pow_mul volume p)]
  exact add_le_add (by simpa only [pow_zero,one_mul] using hb 0 f) (hb p f)

omit [CompleteSpace H] in
lemma poly_integrable {G : Sites n → H} (f : Kernel n)
    (hm : AEStronglyMeasurable G volume) (hb : ∀ x, ‖G x‖ ≤ C * weight p x) :
    Integrable (fun x => f x • G x) := by
  refine ((weight_int p f).const_mul C).mono' (f.continuous.aestronglyMeasurable.smul hm)
    (ae_of_all _ fun x => ?_)
  rw [norm_smul,mul_comm]
  exact (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)).trans_eq (mul_assoc ..)

omit [CompleteSpace H] in
lemma poly_bound {G : Sites n → H} (f : Kernel n) (hb : ∀ x, ‖G x‖ ≤ C * weight p x) :
    ‖∫ x, f x • G x‖ ≤ C * mass p f := by
  rw [mass,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((weight_int p f).const_mul C) (ae_of_all _ fun x => ?_)
  rw [norm_smul,mul_comm]
  exact (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)).trans_eq (mul_assoc ..)

namespace Jet

lemma continuous_limit {F : Kernel n → ℝ → H} (D : Kernel n →L[ℂ] Kernel n)
    (hd : ∀ f t, t ∈ Ioc (0:ℝ) 1 → HasDerivAt (F f) (F (D f) t) t)
    (hb : ∀ f t, t ∈ Ioc (0:ℝ) 1 → t^p * ‖F f t‖ ≤ C * mass p f)
    (ha : ∀ f g t, t ∈ Ioc (0:ℝ) 1 → F (f+g) t = F f t + F g t)
    (hs : ∀ (c : ℂ) f t, t ∈ Ioc (0:ℝ) 1 → F (c • f) t = c • F f t) :
    ∃ L : Kernel n →L[ℂ] H, ∀ f, Tendsto (F f) (𝓝[>] 0) (𝓝 (L f)) := by
  choose L hL hC using boundary hd hb
  let T : Kernel n →ₗ[ℂ] H := {
    toFun := L
    map_add' f g := tendsto_nhds_unique_of_eventuallyEq (hL _) ((hL f).add (hL g))
      (near.mono (ha f g))
    map_smul' c f := tendsto_nhds_unique_of_eventuallyEq (hL _) ((hL f).const_smul c)
      (near.mono (hs c f)) }
  have ht (j : ℕ) : Tendsto (D^[j]) (𝓝 0) (𝓝 0) :=
    (show Tendsto D (𝓝 0) (𝓝 0) by simpa using D.continuous.tendsto 0).iterate j
  have hh (j) : Tendsto (fun f => C * mass p (D^[j] f)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using! ((mass_null p).comp (ht j)).const_mul C
  have h₁ (j) : Tendsto (fun f => F (D^[j] f) 1) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm (fun f => ?_) (hh j)
    simpa only [one_pow,one_mul] using hb (D^[j] f) 1 (right_mem_Ioc.mpr zero_lt_one)
  have h₂ : Tendsto (fun f => correct D F p f 1) (𝓝 0) (𝓝 0) := by
    simpa only [correct,smul_zero,Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (p+1)) (fun j _ => (h₁ j).const_smul (coeff j 1))
  have h₃ := (squeeze_zero_norm hC (hh (p+1))).add h₂
  simp only [sub_add_cancel,add_zero] at h₃
  have h₄ : Continuous T := continuous_of_continuousAt_zero T (by
    rw [ContinuousAt,map_zero]; exact h₃)
  exact ⟨⟨T,h₄⟩,hL⟩

end Jet
end
end ConformalQFT.Spacetime.Wick
