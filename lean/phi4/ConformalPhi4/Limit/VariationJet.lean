import ConformalPhi4.Limit.Cut

/-! 沿裸光滑方向移动的配分函数。用 UM 控制一元四次多项式的各个系数。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (BC UM Jf Vf Gf V1 v1 v2 v0)
variable {Q : Measure Sm} [IsProbabilityMeasure Q] {C : Sm} {j χ : E3 → ℝ} {g μ c : ℝ}

def AllMom (Q : Measure Sm) (f : Sm → ℝ) := UM Q (fun φ _ => f φ)

lemma average_mom {F : Sm → E3 → ℝ} (hf : UM Q F) (hχ : BC χ) (h₀ : ∀ y, 0 ≤ χ y) :
    AllMom Q (fun φ => ∫ y, χ y * F φ y) :=
  hf.int (W := fun _ y => χ y) (hχ.meas.comp measurable_snd) hχ
    (fun _ y => (abs_of_nonneg (h₀ y)).le)

lemma AllMom.abs {f : Sm → ℝ} (h : AllMom Q f) : AllMom Q (fun φ => |f φ|) := by
  refine (show UM Q _ from h).of_le h.1.norm (c := 1) (fun φ x => ?_)
  simp

def quadraticDir (g μ c : ℝ) (χ : E3 → ℝ) (k φ : Sm) :=
   ∫ y, χ y * (v2 g μ c ((φ : E3 → ℝ) y) / 2 * (k : E3 → ℝ) y ^ 2)

def cubicDir (g : ℝ) (χ : E3 → ℝ) (k φ : Sm) :=
   ∫ y, χ y * (4*g*(φ : E3 → ℝ) y * (k : E3 → ℝ) y ^ 3)

def quarticDir (g : ℝ) (χ : E3 → ℝ) (k : Sm) :=
   ∫ y, χ y * (g * (k : E3 → ℝ) y ^ 4)

def directionOne (g μ c : ℝ) (χ j : E3 → ℝ) (k φ : Sm) :=
   Jf j k - V1 χ g μ c φ k

lemma coefficients_um (h : Ward1.GF Q id C) (hχ : BC χ) (h₀ : ∀ y, 0 ≤ χ y)
    (g μ c : ℝ) (j : E3 → ℝ) {k : Sm} (hk : Cs k) :
    AllMom Q (directionOne g μ c χ j k) ∧ AllMom Q (quadraticDir g μ c χ k) ∧
      AllMom Q (cubicDir g χ k) := by
  have hu := BC.ofCont (sm_cont k) hk
  have hK : UM Q (fun _ y => (k : E3 → ℝ) y) := by
    simpa only [mul_one] using (UM.const (P := Q) 1).mul_fun hu
  have ha := average_mom ((Ward1.um_v1 (g := g) (μ := μ) (c := c) h).mul hK) hχ h₀
  have hb := average_mom (((Ward1.um_v2 (g := g) (μ := μ) (c := c) h).const_mul (1/2)).mul
    (hK.pow 2)) hχ h₀
  have hc := average_mom ((h.um.const_mul (4*g)).mul (hK.pow 3)) hχ h₀
  unfold AllMom at *
  refine ⟨(UM.const _).sub ha,?_,hc⟩
  exact hb.congr fun φ _ => by simp [quadraticDir,div_eq_mul_inv,mul_comm (2:ℝ)⁻¹]

def polyD (a b c d t : ℝ) := a - 2*t*b - 3*t^2*c - 4*t^3*d
def polyDD (b c d t : ℝ) := -2*b - 6*t*c - 12*t^2*d
def polyCap (a b c d : ℝ) := |a| + 2*|b| + 6*|c| + 12*|d|

lemma poly_bounds (a b c d : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    |polyD a b c d t| ≤ polyCap a b c d ∧ |polyDD b c d t| ≤ polyCap a b c d := by
  have hu : |t|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) ht
  have hv : |t|^3 ≤ 1 := pow_le_one₀ (abs_nonneg _) ht
  rw [sq_abs] at hu
  constructor
  · refine (abs_sub ..).trans ((add_le_add_left (abs_sub ..) _).trans ?_)
    have h := abs_sub a (2*t*b)
    simp only [polyCap,abs_mul,abs_pow] at h ⊢
    norm_num at h ⊢
    linarith [mul_le_of_le_one_left (abs_nonneg b) ht,mul_le_of_le_one_left (abs_nonneg c) hu,
      mul_le_of_le_one_left (abs_nonneg d) hv,abs_nonneg c,abs_nonneg d]
  · refine (abs_sub ..).trans ((add_le_add_left (abs_sub ..) _).trans ?_)
    simp only [polyCap,abs_mul,abs_pow]
    norm_num
    linarith [mul_le_of_le_one_left (abs_nonneg c) ht,mul_le_of_le_one_left (abs_nonneg d) hu,
      abs_nonneg a]

def lineD (g μ c : ℝ) (χ j : E3 → ℝ) (k φ : Sm) :=
  polyD (directionOne g μ c χ j k φ) (quadraticDir g μ c χ k φ) (cubicDir g χ k φ) (quarticDir g χ k)

def lineDD (g μ c : ℝ) (χ : E3 → ℝ) (k φ : Sm) :=
  polyDD (quadraticDir g μ c χ k φ) (cubicDir g χ k φ) (quarticDir g χ k)

lemma moved_deriv (hj : BC j) (hχ : BC χ) (g μ c : ℝ) (k φ : Sm) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Gf j χ g μ c (φ + s • k))
      (Gf j χ g μ c (φ + t • k) * lineD g μ c χ j k φ t) t := by
  have hd : HasDerivAt (fun s : ℝ => Jf j (φ+s • k) - Vf χ g μ c (φ+s • k))
      (lineD g μ c χ j k φ t) t := by
    simp only [Ward1.Jf_line hj,Ward1.Vf_line hχ]
    unfold lineD polyD directionOne quadraticDir cubicDir quarticDir
    convert! (((hasDerivAt_id' t).mul_const (Jf j k)).const_add (Jf j φ)).sub
      ((((((hasDerivAt_id' t).mul_const (V1 χ g μ c φ k)).const_add (Vf χ g μ c φ)).add
        ((hasDerivAt_pow 2 t).mul_const (quadraticDir g μ c χ k φ))).add
        ((hasDerivAt_pow 3 t).mul_const (cubicDir g χ k φ))).add
        ((hasDerivAt_pow 4 t).mul_const (quarticDir g χ k))) using 1
    simp only [quadraticDir,cubicDir,quarticDir]; norm_num; ring
  exact hd.exp

lemma lineD_deriv (g μ c : ℝ) (χ j : E3 → ℝ) (k φ : Sm) (t : ℝ) :
    HasDerivAt (lineD g μ c χ j k φ) (lineDD g μ c χ k φ t) t := by
  unfold lineD lineDD polyD polyDD
  generalize directionOne g μ c χ j k φ = a
  generalize quadraticDir g μ c χ k φ = b
  generalize cubicDir g χ k φ = u
  generalize quarticDir g χ k = v
  convert! ((((hasDerivAt_const t a).sub (((hasDerivAt_id' t).const_mul 2).mul_const b)).sub
    (((hasDerivAt_pow 2 t).const_mul 3).mul_const u)).sub
    (((hasDerivAt_pow 3 t).const_mul 4).mul_const v)) using 1
  norm_num; ring

end
end ConformalPhi4.Limit
