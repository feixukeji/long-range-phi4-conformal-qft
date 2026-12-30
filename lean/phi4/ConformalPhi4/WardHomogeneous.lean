import ConformalPhi4.WardEvenOrigin
import ConformalPhi4.WardProjectionMatch

/-! Matching a homogeneous polynomial of degree n. Lower orders are
unchanged and order n picks up the weight at zero. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g V Q : E → ℂ} {j n : ℕ}

def diag (j : ℕ) (f : E → ℂ) (v : E) :=
  iteratedFDeriv ℝ j f 0 (fun _ => v)

def Homogeneous (n : ℕ) (Q : E → ℂ) : Prop := ∀ t : ℝ, ∀ v, Q (t • v) = (t^n) • Q v

def peel (f Q V : E → ℂ) (x : E) := f x - Q x * Complex.exp (-V x)

theorem diag_line (hf : ContDiff ℝ 9 f) (hj : j ≤ 9) (v : E) :
    diag j f v = iteratedDeriv j (fun t : ℝ => f (t • v)) 0 := by
  simpa only [zero_add,diag] using (iteratedDeriv_affine hf 0 v hj).symm

lemma ray_power {g : ℝ → ℂ} (hg : ContDiffAt ℝ j g 0) (a : ℂ) (hj : j ≤ n) :
    iteratedDeriv j (fun t : ℝ => (t^n) • a * g t) 0 =
      if j = n then (n.factorial:ℂ)*a*g 0 else 0 := by
  have hf : ContDiffAt ℝ j (fun t : ℝ => (t^n) • a) 0 := (contDiffAt_id.pow n).smul contDiffAt_const
  rw [iteratedDeriv_fun_mul hf hg]
  have hp (k : ℕ) :
      iteratedDeriv k (fun t : ℝ => (t^n) • a) 0 = if k = n then (n.factorial:ℂ)*a else 0 := by
    rw [iteratedDeriv_smul_const (contDiffAt_id.pow n),iteratedDeriv_fun_pow_zero]
    split <;> simp [Complex.real_smul]
  rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_self j))]
  · rw [hp]
    split_ifs with he
    · subst j; simp
    · simp
  · intro i hi h
    have h' : i ≠ n := by have := mem_range.mp hi; omega
    rw [hp,if_neg h',mul_zero,zero_mul]

theorem diag_peel (hf : ContDiff ℝ 9 f) (hQ : ContDiff ℝ 9 Q)
    (hV : ContDiff ℝ 9 V) (hm : Homogeneous n Q) (hj : j ≤ n) (h9 : j ≤ 9) (v : E) :
    diag j (peel f Q V) v =
      diag j f v - if j = n then (n.factorial:ℂ)*Q v*Complex.exp (-V 0) else 0 := by
  have h₁ : ContDiff ℝ 9 (peel f Q V) := hf.sub (hQ.mul hV.neg.cexp)
  have ht : ContDiff ℝ 9 (fun t : ℝ => t • v) := contDiff_id.smul contDiff_const
  have h₂ : ContDiffAt ℝ j (fun t : ℝ => f (t • v)) 0 :=
    ((hf.comp ht).of_le (by exact_mod_cast h9)).contDiffAt
  have h₃ : ContDiffAt ℝ j (fun t : ℝ => Complex.exp (-V (t • v))) 0 :=
    ((hV.neg.cexp.comp ht).of_le (by exact_mod_cast h9)).contDiffAt
  have h₄ : ContDiffAt ℝ j (fun t : ℝ => (t^n) • Q v * Complex.exp (-V (t • v))) 0 := ((contDiffAt_id.pow n).smul (contDiffAt_const (c := Q v))).mul h₃
  rw [diag_line h₁ h9,diag_line hf h9]
  simp only [peel,hm _ v]
  rw [iteratedDeriv_fun_sub h₂ h₄,ray_power h₃ _ hj,zero_smul]

theorem hess_diag (f : E → ℂ) (v : E) : hess f v v = diag 2 f v := (second_apply f (fun _ => v)).symm

theorem polarization (hf : ContDiff ℝ 9 f) (u v : E) :
    diag 2 f (u+v) - diag 2 f u - diag 2 f v = 2*hess f u v := by
  have hs : IsSymmSndFDerivAt ℝ f 0 := hf.contDiffAt.isSymmSndFDerivAt (by norm_num)
  have he : hess f v u = hess f u v := hs _ _
  simp only [← hess_diag,map_add,add_apply,he]
  ring

lemma Homogeneous.neg (hm : Homogeneous n Q) (he : Even n) (v : E) : Q (-v) = Q v := by
  simpa [he.neg_one_pow] using hm (-1) v

theorem peel_even (hf : ∀ v, f (-v) = f v) (hV : ∀ v, V (-v) = V v)
    (hm : Homogeneous n Q) (he : Even n) (v : E) : peel f Q V (-v) = peel f Q V v := by
  simp only [peel,hf,hV,hm.neg he]

end
end ConformalPhi4.BMS.Projection
