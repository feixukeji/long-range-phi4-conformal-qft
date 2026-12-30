import ConformalPhi4.UV.Marked.Single

/-! 一个放大后的单层源同时控制移位和高斯因子。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {n d j i r : ℕ} {f : Test} {u : Sm} {M t : ℝ}

lemma scale_jet (O : Orbit P e) (k : ℕ) (u : Sm) (a : Fin 3 → ℕ) (x : E3) :
    (pa a (O.scale k u) : E3 → ℝ) x =
      amp P e k * ((P.L:ℝ)^k)^(a 0+a 1+a 2) * (pa a u : E3 → ℝ) (((P.L:ℝ)^k) • x) := by
  rw [Orbit.scale,lv,pa_scl,scl_apply,Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_natCast]
  rfl

lemma scale_arith {t l z s r A B C : ℝ} (hl : 0 < l) (hz : 0 < z) (hs : 0 < s) (hr : 0 < r)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (ht : t*A ≤ 4*s) (k : ℕ) :
    t * (s*l * (r*z)^k * (A*B*((s⁻¹)^2*(r⁻¹)^k*C))) ≤ 4*l*z^k*B*C := by
  calc
    _ = (t*A)*(l*z^k*B*C/s) := by rw [mul_pow,inv_pow r k]; field_simp
    _ ≤ 4*s*(l*z^k*B*C/s) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by field_simp

def shellCost (O : Orbit P e) (f : Test) (a : Fin 3 → ℕ) :=
  4 * amp P e 1 * (P.L:ℝ)^(a 0+a 1+a 2) * Volume.mass (f ∘ euclid) * jetCost O a

lemma shell_nn (O : Orbit P e) (f : Test) (a : Fin 3 → ℕ) : 0 ≤ shellCost O f a := by
  have hb : 0 ≤ Volume.mass (f ∘ euclid) := integral_nonneg fun _ => abs_nonneg _
  have := amp_pos P e 1
  have := O.S.D.cS_nonneg []
  have := O.S.D.cS_nonneg (wd a)
  unfold shellCost jetCost
  positivity

lemma shell_jet (H : Ready W w e) (O : Orbit P e) (hf : HasCompactSupport f) (n d : ℕ)
    (a : Fin 3 → ℕ) (x : E3) :
    |(pa a (O.scale (n+d+1) ((toll d)⁻¹ • shellShift H O n (n+d) f)) : E3 → ℝ) x| ≤
      shellCost O f a := by
  let i := n+d
  let k := a 0+a 1+a 2
  have hs := source_compact P e n hf
  have hi := pow_pos (zero_lt_one.trans P.L1) i
  have hh (z : E3) :
      |(pa a (shellShift H O n i f) : E3 → ℝ) z| ≤
        amp P e n * Volume.mass (f ∘ euclid) *
        (((amp P e i)⁻¹)^2 * (((P.L:ℝ)^i)⁻¹)^k * jetCost O a) := by
    rw [shellShift,singleShift,pa_wd,pw_cvl_right hs,← pa_wd,← source_mass P e n]
    exact cvl_bd hs fun _ _ => single_derivative H O i a _
  have hl := zero_lt_one.trans P.L1
  have ha := amp_pos P e 1
  rw [map_smul,map_smul]
  change |(toll d)⁻¹ * (pa a (O.scale (i+1) (shellShift H O n i f)) : E3 → ℝ) x| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr (toll_pos d)),scale_jet,abs_mul,
    abs_of_pos (mul_pos (amp_pos P e _) (pow_pos (pow_pos hl _) _))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh _)
    (mul_pos (amp_pos P e _) (pow_pos (pow_pos hl _) _)).le) (inv_pos.mpr (toll_pos d)).le).trans ?_
  rw [amp_add P e i 1,pow_succ _ i]
  exact scale_arith ha hl (amp_pos P e i) hi
    (integral_nonneg fun _ => abs_nonneg _) (by
      unfold jetCost; have := O.S.D.cS_nonneg []; have := O.S.D.cS_nonneg (wd a); positivity)
    (toll_bound O n d) k

theorem shell_supported (H : Ready W w e) (O : Orbit P e) (hf : InBall 1 f) (n d : ℕ) :
    Supported O (n+d+1) 1 ((toll d)⁻¹ • shellShift H O n (n+d) f)
      (∑ a ∈ mi 6, shellCost O f a) := by
  constructor
  · intro x hx
    rw [map_smul]
    change _ * (O.scale (n+d+1) (shellShift H O n (n+d) f) : E3 → ℝ) x = 0
    rw [shell_off H O hf (by omega : n ≤ n+d) (by simpa using hx),mul_zero]
  exact fun a ha x => (shell_jet H O hf.compact n d a x).trans
    (single_le_sum (f := shellCost O f) (fun _ _ => shell_nn ..) ha)

lemma Supported.sup (hu : Supported O i r u M) (x : E3) :
    |(u : E3 → ℝ) x| ≤ M / amp P e i := by
  have hp := pow_pos (zero_lt_one.trans P.L1) i
  have hh := hu.jet 0 (mem_mi.mpr (by simp)) (((P.L:ℝ)^i)⁻¹ • x)
  rw [pa_zero,scale_eval,smul_inv_smul₀ hp.ne',abs_mul,abs_of_pos (amp_pos ..),mul_comm] at hh
  exact (le_div_iff₀ (amp_pos ..)).mpr hh

lemma Supported.nonneg (hu : Supported O i r u M) : 0 ≤ M :=
  (abs_nonneg _).trans (hu.jet 0 (mem_mi.mpr (by simp)) 0)

lemma Supported.gain_bound (hu : Supported O i r (t • u) M)
    (hf : HasCompactSupport f) (ht : 0 ≤ t) (hw : t * amp P e n ≤ 4 * amp P e i) :
    gain (source P.L (scalingDimension e) n f) u t ≤
      Real.exp (4 * Volume.mass (f ∘ euclid) * M / 2) := by
  let q := source P.L (scalingDimension e) n f
  have hi := ((sm_cont q).integrable_of_hasCompactSupport (μ := volume)
    (source_compact P e n hf)).abs
  have hm := hu.nonneg
  have hp := amp_pos P e i
  have hT : 0 ≤ Volume.mass (f ∘ euclid) := integral_nonneg fun _ => abs_nonneg _
  have hx : ell q (t • u) ≤ M / amp P e i * (amp P e n * Volume.mass (f ∘ euclid)) := by
    refine ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le).trans ((norm_integral_le_of_norm_le
      (f := fun x => ((t • u : Sm) : E3 → ℝ) x * (q : E3 → ℝ) x)
      (hi.const_mul (M / amp P e i)) (ae_of_all _ fun x => ?_)).trans ?_)
    · rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_right (hu.sup _) (abs_nonneg _)
    rw [integral_const_mul]; unfold q; rw [source_mass]
  rw [gain,Real.exp_le_exp,sq,mul_assoc,← ell_smul]
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine (mul_le_mul_of_nonneg_left hx ht).trans ?_
  calc
    _ = t * amp P e n * (M * Volume.mass (f ∘ euclid) / amp P e i) := by ring
    _ ≤ 4 * amp P e i * (M * Volume.mass (f ∘ euclid) / amp P e i) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by field_simp

end
end ConformalPhi4.Flow.FC.UV.Marked
