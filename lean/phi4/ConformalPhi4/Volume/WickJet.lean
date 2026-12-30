import ConformalPhi4.Volume.RatioJet
import ConformalPhi4.Volume.Terminal

/-! Uniform two-jet of the Wick action on a single block. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Jet Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε}

def vPath (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (f : Sm) (l : Blk) (t : ℝ) :=
  ∫ y in cb l, wc (quartic A g m n) (massTerm A g m n) (A.J.D.cov.C 0) (t*(f:E3 → ℝ) y)

def vConstant (P : Plan N) := P.coeff * ((P.L:ℝ)^4 + (P.L:ℝ)^2 + 1)

lemma vConstant_pos (P : Plan N) : 0 < vConstant P :=
  mul_pos P.coeff_pos (by positivity)

lemma radius_L (A : D.Dynamics P ε) : A.S.rg.t ≤ (P.L:ℝ) := by
  change (P.L:ℝ)^((3+ε)/4) ≤ _
  exact (Real.rpow_le_rpow_of_exponent_le P.L1.le (by linarith [A.S.small.range.2] :
    (3+ε)/4 ≤ 1)).trans_eq (Real.rpow_one _)

lemma block_moment {f : Sm} {l : Blk} (hf : C2 l.pos f ≤ A.S.rg.t) (n : ℕ) :
    |∫ y in cb l, (f:E3 → ℝ) y ^ n| ≤ (P.L:ℝ)^n := by
  have ht : IntegrableOn (fun y => (f:E3 → ℝ) y ^ n) (cb l) := ct_cb ((sm_cont _).pow n) _
  have hh : ∀ y ∈ cb l, |(f:E3 → ℝ) y ^ n| ≤ (P.L:ℝ)^n := by
    intro y hy
    have hu := le_C2 f (α := 0) (by simp) (cb_sub_cube hy)
    rw [pa_zero] at hu
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu.trans (hf.trans (radius_L A))) _
  refine abs_integral_le_integral_abs.trans ?_
  have hb := setIntegral_mono_on ht.abs (integrableOn_const (by rw [cb_vol]; simp)) (cb_meas l) hh
  simpa [Measure.real] using hb

lemma wick_path (l : Blk) (f : Sm) (g m c t : ℝ) :
    (∫ y in cb l, wc g m c (t*(f:E3 → ℝ) y)) =
      g*(∫ y in cb l, (f:E3 → ℝ) y ^ 4)*t^4 +
      (m - 6*g*c)*(∫ y in cb l, (f:E3 → ℝ) y ^ 2)*t^2 + (3*g*c^2-m*c) := by
  have hi (n : ℕ) : IntegrableOn (fun y => (f:E3 → ℝ) y ^ n) (cb l) := ct_cb ((sm_cont _).pow n) _
  have hc : IntegrableOn (fun _ => 3*g*c^2-m*c) (cb l) := integrableOn_const (by rw [cb_vol]; simp)
  simp only [wc,mul_pow,← mul_assoc]
  erw [integral_add (((hi 4).const_mul (g*t^4)).add ((hi 2).const_mul ((m-6*g*c)*t^2))) hc,
    integral_add ((hi 4).const_mul _) ((hi 2).const_mul _),integral_const_mul,integral_const_mul,
    setIntegral_const]
  simp [Measure.real,cb_vol]
  ring

lemma J_monomial (b : ℝ) (n : ℕ) :
    D2at (fun t : ℝ => (b:ℂ)*(t:ℂ)^n) 0 ∧ Jet.J (fun t : ℝ => (b:ℂ)*(t:ℂ)^n) 0 ≤ |b| := by
  refine ⟨(d2at_const _ _).mul (J_power n).1,(J_smul_le _ (J_power n).1).trans ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (J_power n).2

theorem vPath_jet (hc : A.Critical g m) (n : ℕ) {l : Blk} {f : Sm} (hf : C2 l.pos f ≤ A.S.rg.t) :
    D2at (fun t => (vPath A g m n f l t:ℂ)) 0 ∧
      Jet.J (fun t => (vPath A g m n f l t:ℂ)) 0 ≤ vConstant P * ε := by
  let u := quartic A g m n
  let w := massTerm A g m n
  let c := A.J.D.cov.C 0
  let B := fun r : ℕ => ∫ y in cb l, (f:E3 → ℝ) y ^ r
  have hv := terminal_good hc n
  have hp := mul_nonneg P.coeff_pos.le A.S.small.range.1.le
  have h₄ : |u*B 4| ≤ P.coeff*ε * (P.L:ℝ)^4 := by
    rw [abs_mul,abs_of_pos (quartic_pos hc n)]
    exact mul_le_mul hv.hi (block_moment (A := A) hf 4) (abs_nonneg _) hp
  have h₂ : |(w-6*u*c)*B 2| ≤ P.coeff*ε * (P.L:ℝ)^2 := by
    rw [abs_mul]
    exact mul_le_mul hv.c2 (block_moment (A := A) hf 2) (abs_nonneg _) hp
  have e : (fun t => (vPath A g m n f l t:ℂ)) =
      fun t : ℝ => ((u*B 4:ℝ):ℂ) * (t:ℂ)^4 + (((w-6*u*c)*B 2:ℝ):ℂ) * (t:ℂ)^2 +
        ((3*u*c^2-w*c:ℝ):ℂ) := by
    funext t
    rw [vPath,wick_path]; push_cast; rfl
  rw [e]
  obtain ⟨hd,hj⟩ := J_monomial (u*B 4) 4
  obtain ⟨hd',hj'⟩ := J_monomial ((w-6*u*c)*B 2) 2
  have h₀ := d2at_const ((3*u*c^2-w*c:ℝ):ℂ) 0
  refine ⟨(hd.add hd').add h₀,(J_add_le (hd.add hd') h₀).trans ?_⟩
  rw [J_const,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add ((J_add_le hd hd').trans (add_le_add (hj.trans h₄) (hj'.trans h₂)))
    hv.c0).trans_eq ?_
  unfold vConstant; ring

end
end ConformalPhi4.Volume
