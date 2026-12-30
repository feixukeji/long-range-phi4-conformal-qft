import ConformalPhi4.BMS.LinearPolynomial

/-! (RF) 的精确消去。先对任意射线算二、四阶系数，再用极化求混合读数。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Linear
open Flow Flow.FC Tiling Classical Spatial Projection
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

private def ray (a b c : ℂ) (t : ℝ) := a + t^2 • b + t^4 • c
private def damp (a b c : ℂ) (t : ℝ) := Complex.exp (-ray a b c t)

private lemma ray_cd (a b c : ℂ) (j : ℕ) : ContDiff ℝ j (ray a b c) :=
  (contDiff_const.add ((contDiff_id.pow 2).smul contDiff_const)).add
    ((contDiff_id.pow 4).smul contDiff_const)

private lemma ray_d (a b c : ℂ) (j : ℕ) : iteratedDeriv j (ray a b c) 0 =
    (if j = 0 then a else 0) + (if j = 2 then 2*b else 0) +
    (if j = 4 then 24*c else 0) := by
  have hc (k : ℕ) (a : ℂ) : ContDiffAt ℝ j (fun t : ℝ => t^k • a) 0 :=
    (contDiffAt_id.pow k).smul contDiffAt_const
  have he : ray a b c = fun t : ℝ => t^0 • a + t^2 • b + t^4 • c := by
    funext t; simp [ray]
  rw [he,iteratedDeriv_fun_add ((hc 0 a).add (hc 2 b)) (hc 4 c),
    iteratedDeriv_fun_add (hc 0 a) (hc 2 b)]
  rw [iteratedDeriv_smul_const (contDiffAt_id.pow 0),iteratedDeriv_smul_const (contDiffAt_id.pow 2),
    iteratedDeriv_smul_const (contDiffAt_id.pow 4)]
  simp only [iteratedDeriv_fun_pow_zero]
  split_ifs <;> norm_num [Nat.factorial,Complex.real_smul]

private lemma damp_succ (a b c : ℂ) (j : ℕ) :
    iteratedDeriv (j+1) (damp a b c) 0 =
      ∑ i ∈ range (j+1), (j.choose i:ℂ) * iteratedDeriv i (damp a b c) 0 *
        (-iteratedDeriv (j-i+1) (ray a b c) 0) := by
  have hs : ContDiff ℝ j (damp a b c) := (ray_cd a b c j).neg.cexp
  have hd : ContDiff ℝ j (deriv (fun t => -ray a b c t)) :=
    ((contDiff_succ_iff_deriv (n := j)).mp (ray_cd a b c (j+1)).neg).2.2
  have he : deriv (damp a b c) = fun t => damp a b c t * deriv (fun u => -ray a b c u) t := by
    funext t
    exact (((ray_cd a b c 1).neg.differentiable (by simp) t).hasDerivAt.cexp).deriv
  rw [iteratedDeriv_succ',he,iteratedDeriv_fun_mul hs.contDiffAt hd.contDiffAt]
  refine sum_congr rfl fun i _ => ?_
  rw [← iteratedDeriv_succ',iteratedDeriv_fun_neg]

private lemma damp_d (a b c : ℂ) :
    iteratedDeriv 2 (damp a b c) 0 = Complex.exp (-a) * (-2*b) ∧
    iteratedDeriv 4 (damp a b c) 0 = Complex.exp (-a) * (3*(2*b)^2-24*c) := by
  have h0 : damp a b c 0 = Complex.exp (-a) := by simp [damp,ray]
  have h₂ := damp_succ a b c 1
  have h₄ := damp_succ a b c 3
  norm_num [sum_range_succ,Nat.choose,ray_d,h0] at h₂ h₄
  constructor
  · rw [h₂]; ring
  · rw [h₄,h₂]; ring

private lemma match_ray (a b c u v w : ℂ) :
    let F := fun t => ray a b c t * damp u v w t
    iteratedDeriv 2 F 0 = (2*b - a*(2*v))*Complex.exp (-u) ∧
    iteratedDeriv 4 F 0 =
      (24*c - 6*(2*b)*(2*v) + a*(3*(2*v)^2 - 24*w))*Complex.exp (-u) := by
  intro F
  have hd (j : ℕ) : ContDiff ℝ j (damp u v w) := (ray_cd u v w j).neg.cexp
  have h0 : damp u v w 0 = Complex.exp (-u) := by simp [damp,ray]
  have h (j : ℕ) := iteratedDeriv_fun_mul (x := (0:ℝ)) (ray_cd a b c j).contDiffAt
    (hd j).contDiffAt
  obtain ⟨h₂,h₄⟩ := damp_d u v w
  have hz : ray a b c 0 = a := by simp [ray]
  constructor
  · unfold F; rw [h 2]; norm_num [sum_range_succ,Nat.choose,ray_d,h0,hz,h₂]; ring
  · unfold F; rw [h 4]; norm_num [sum_range_succ,Nat.choose,ray_d,h0,hz,h₂,h₄]; ring

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X
local notation "o" => Spatial.one σ hσ X

def correction (a v : Fin 6 → ℂ) (φ : V) := poly a φ * Complex.exp (-poly v φ)

private lemma diag_correction (a v : Fin 6 → ℂ)
    (hs : ContDiff ℝ 9 (correction (hσ := hσ) (X := X) a v)) (φ : V) :
    diag 2 (correction a v) φ = (2*b₂ a φ - X.card*a 5*(2*b₂ v φ))*Complex.exp (-(X.card*v 5)) ∧
    diag 4 (correction a v) φ =
      (24*b₄ a φ - 6*(2*b₂ a φ)*(2*b₂ v φ) + X.card*a 5*(3*(2*b₂ v φ)^2 - 24*b₄ v φ))*
        Complex.exp (-(X.card*v 5)) := by
  rw [diag_line hs (by decide : 2 ≤ 9),diag_line hs (by decide : 4 ≤ 9)]
  simp only [correction,poly_ray]
  exact match_ray ..

def extract (X : Finset Blk) (g m : ℂ) (b : ℝ) (f : Field σ hσ X → ℂ) :=
  remainderCoefficients X.card g m b (f 0) (diag 2 f (Spatial.one σ hσ X)) (diag 4 f (Spatial.one σ hσ X))
    (fun i => hess f (Spatial.one σ hσ X) (axis σ hσ X (bar X) i))

lemma extract_eq {M : Measure Sm} {R : V → ℂ} (g m : ℂ) (b : ℝ)
    (hf : ContDiff ℝ 9 (averagedR M (restrictSmooth σ hσ X) R)) :
    extractR M (restrictSmooth σ hσ X) R g m b =
      extract X g m b (averagedR M (restrictSmooth σ hσ X) R) := by
  let f := averagedR M (restrictSmooth σ hσ X) R
  have h (v : V) : iteratedDeriv 2 (fun t : ℝ => f (t • v)) 0 = diag 2 f v :=
    (diag_line hf (by decide) v).symm
  have h₄ : iteratedDeriv 4 (fun t : ℝ => f (t • o)) 0 = diag 4 f o :=
    (diag_line hf (by decide : 4 ≤ 9) o).symm
  have hm (i : Fin 3) : let y := axis σ hσ X (bar X) i
      (diag 2 f (o+y) - diag 2 f o - diag 2 f y)/2 = hess f o y := by
    intro y
    rw [polarization hf]; ring
  unfold extractR extract
  change remainderCoefficients _ _ _ _ (iteratedDeriv 0 (fun t : ℝ => f (t • o)) 0)
    (iteratedDeriv 2 (fun t : ℝ => f (t • o)) 0) (iteratedDeriv 4 (fun t : ℝ => f (t • o)) 0)
    (fun i => let y := axis σ hσ X (bar X) i
      (iteratedDeriv 2 (fun t : ℝ => f (t • (o+y))) 0 - iteratedDeriv 2 (fun t : ℝ => f (t • o)) 0 -
        iteratedDeriv 2 (fun t : ℝ => f (t • y)) 0) / 2) = _
  simp only [iteratedDeriv_zero,zero_smul,h,h₄,hm]
  rfl

private lemma extract_vals (g m : ℂ) (b : ℝ) (f : V → ℂ) :
    let a := extract X g m b f
    let v := wick g m b
    let k : ℂ := X.card
    let E := Complex.exp (k*v 5)/k
    a 5 = E * f 0 ∧ a 1 = E / 2 * (diag 2 f o + f 0 * (2*k*v 1)) ∧
    a 0 = E / 24 * (diag 4 f o + 6 * diag 2 f o * (2*k*v 1) + f 0 * (24*k*v 0) +
      3*f 0*(2*k*v 1)^2) ∧
    ∀ i : Fin 3, a (i.castAdd 3 + 2) = E * hess f o (axis σ hσ X (bar X) i) := by
  exact ⟨rfl,rfl,rfl,fun i => by fin_cases i <;> rfl⟩

theorem matched (hX : X.Nonempty) (g m : ℂ) (b : ℝ) {f : V → ℂ}
    (hf : ContDiff ℝ 9 f)
    (hc : ContDiff ℝ 9 (correction (hσ := hσ) (X := X) (extract X g m b f) (wick g m b))) :
    flat (bar X) (fun φ => f φ - correction (extract X g m b f) (wick g m b) φ) := by
  let a := extract X g m b f
  let v := wick g m b
  let k : ℂ := X.card
  let E := Complex.exp (k*v 5)/k
  have hk : k ≠ 0 := by unfold k; exact_mod_cast (card_pos.mpr hX).ne'
  have hid : k * E * Complex.exp (-(k*v 5)) = 1 := by
    unfold E
    rw [mul_div_cancel₀ _ hk,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  let J := fun φ : V => f φ - correction a v φ
  have hj : ContDiff ℝ 9 J := hf.sub hc
  have he (j : ℕ) (hj' : j ≤ 9) (φ : V) : diag j J φ = diag j f φ - diag j (correction a v) φ := by
    unfold Projection.diag J
    rw [fun_iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hj')).contDiffAt
      (hc.of_le (by exact_mod_cast hj')).contDiffAt,sub_apply]
  have h₂ (φ : V) : diag 2 J φ = diag 2 f φ -
      (2*b₂ a φ - k*a 5*(2*b₂ v φ))*Complex.exp (-(k*v 5)) := by
    rw [he _ (by decide),(diag_correction a v hc φ).1]
  obtain ⟨h0,h2,h4,hc'⟩ := extract_vals g m b f
  have ha := one_values (hσ := hσ) (X := X) a
  have hv := one_values (hσ := hσ) (X := X) v
  change a 5 = E * f 0 at h0
  change a 1 = E / 2 * (diag 2 f o + f 0 * (2*k*v 1)) at h2
  change a 0 = E / 24 * (diag 4 f o + 6 * diag 2 f o * (2*k*v 1) + f 0 * (24*k*v 0) +
    3*f 0*(2*k*v 1)^2) at h4
  change flat (bar X) J
  refine ⟨?_,?_,fun i => ?_,?_⟩
  · unfold J correction
    rw [poly_zero,poly_zero,h0]
    change f 0 - k*(E*f 0)*Complex.exp (-(k*v 5)) = 0
    linear_combination -f 0 * hid
  · rw [hess_diag,h₂,ha.1,hv.1,h2,h0]
    change diag 2 f o - (2*(k*_) - k*_*(2*(k*v 1)))*_ = 0
    linear_combination -diag 2 f o * hid
  · let y := axis σ hσ X (bar X) i
    have hpol := polarization hj o y
    rw [h₂,h₂,h₂] at hpol
    have ha' := b₂_cross (hσ := hσ) hX a i
    have hv' := b₂_cross (hσ := hσ) hX v i
    change b₂ a (o+y) - b₂ a o - b₂ a y = k * a (i.castAdd 3 + 2) at ha'
    change b₂ v (o+y) - b₂ v o - b₂ v y = k * v (i.castAdd 3 + 2) at hv'
    have hmix : a (i.castAdd 3 + 2) = E * hess f o y := hc' i
    rw [hmix] at ha'
    rw [show v (i.castAdd 3 + 2) = 0 from wick_cross g m b i] at hv'
    change hess J o y = 0
    linear_combination (polarization hf o y - hpol)/2 -
      Complex.exp (-(k*v 5))*ha' + k*a 5*Complex.exp (-(k*v 5))*hv' - hess f o y*hid
  · change diag 4 J o = 0
    rw [he _ (by decide),(diag_correction a v hc o).2,ha.1,ha.2,hv.1,hv.2,h4,h2,h0]
    unfold k at hid ⊢
    linear_combination -diag 4 f o * hid

end
end ConformalPhi4.BMS.Order.Linear
