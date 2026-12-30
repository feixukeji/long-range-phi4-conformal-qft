import ConformalQFT.TwistGainBasic

/-! All positive-order coefficients gain the small direction factor.
The value is controlled on the radial segment, using only one derivative. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (reg along)
noncomputable section
set_option maxHeartbeats 1400000

variable {a : ℕ} {h κ b r t : ℝ} {X : Finset (Volume.Site a)} {φ f : Sm} {u : Sm → ℂ}

lemma Dir.normalize (hr : 0 < r) (hf : Dir (r*h) X f) : Dir h X (r⁻¹ • f) := by
  refine ⟨twisted_mul hf.1 _,fun x hx => ?_⟩
  rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr]
  exact hf.2 x hx

lemma radial (hk : 0 ≤ κ) (hb : 0 ≤ b) (hu : NineBound h κ X u b)
    (ht : 0 < t) (hp : Dir (t*h) X φ) :
    ‖u φ - u 0‖ ≤ t * (b * reg κ X φ) := by
  let v := t⁻¹ • φ
  have hv : Dir h X v := hp.normalize ht
  have hd := (hu 0 (twisted_zero _) v hv).1
  have h₁ (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      ‖deriv (along u 0 v) s‖ ≤ b * reg κ X φ := by
    have h := (norm_iter_le (by decide : 1 ≤ 9) (along u 0 v) s).trans
      (mul_le_mul_of_nonneg_left (hu.time (twisted_zero a) hv s) (by positivity))
    simp only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,zero_add,v,smul_smul,
      ← div_eq_mul_inv] at h
    exact h.trans (mul_le_mul_of_nonneg_left (reg_mul hk _ _
      ⟨div_nonneg hs.1 ht.le,(div_le_one ht).mpr hs.2⟩) hb)
  have h := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (f := along u 0 v) (fun s _ => hd.differentiable (by norm_num) s) h₁
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
  simpa only [along,v,smul_inv_smul₀ ht.ne',zero_smul,zero_add,sub_zero,
    Real.norm_of_nonneg ht.le,mul_comm _ t] using h

lemma directional (hh : 0 < h) (hk : 0 ≤ κ) (hb : 0 ≤ b)
    (hu : NineBound h κ X u b) (hr : 0 < r) (hr' : 2*r ≤ 1)
    {q : ℝ} (hq : 0 ≤ q) (hp : Dir (r*q) X φ) (hf : Dir (2*r*h) X f) :
    ContDiff ℝ 9 (along u φ f) ∧
    Jn 9 (along u φ f) 0 ≤ r * (5 + q/h) * (b * reg κ X φ) + ‖u 0‖ := by
  have hd : Dir h X f :=
    ⟨hf.1,fun x hx => (hf.2 x hx).trans (mul_le_of_le_one_left hh.le hr')⟩
  refine ⟨(hu _ hp.1 _ hd).1,?_⟩
  let F := along u φ ((2*r)⁻¹ • f)
  have hr₂ : 0 < 2*r := by positivity
  obtain ⟨hF,hJ⟩ := hu _ hp.1 _ (hf.normalize hr₂)
  let G := fun s => F s - u φ
  have hG : ContDiff ℝ 9 G := hF.sub contDiff_const
  have hz : ∀ m < 1, iteratedDeriv m G 0 = 0 := by
    intro m hm
    have : m = 0 := by omega
    simp [this,G,F,along]
  have he (s : ℝ) : G (2*r*s) + u φ = along u φ f s := by
    rw [show G (2*r*s) = F (2*r*s) - u φ from rfl,sub_add_cancel]
    unfold F along
    rw [mul_comm (2*r),mul_smul,smul_inv_smul₀ hr₂.ne']
  have h₂ : Jn 9 G 0 ≤ 2 * (b * reg κ X φ) := by
    refine (Jn_sub_le hF (contDiff_const (c := u φ)) 0).trans ?_
    rw [Jn_const,two_mul (b * reg κ X φ)]
    exact add_le_add hJ (hu.size hh.le hp.1)
  have h₃ := (scale_vanishing hG hz hr₂.le hr').trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ : ‖u φ‖ ≤ r * (1 + q/h) * (b * reg κ X φ) + ‖u 0‖ := by
    have ht : 0 < r*(1+q/h) := by positivity
    have ha : r*q ≤ r*(1+q/h)*h := by field_simp; nlinarith
    exact (norm_le_norm_sub_add (u φ) (u 0)).trans (add_le_add_left
      (radial hk hb hu ht ⟨hp.1,fun x hx => (hp.2 x hx).trans ha⟩) _)
  have h₅ : ContDiff ℝ 9 (fun s : ℝ => G (2*r*s)) :=
    hG.comp (contDiff_const.mul contDiff_id)
  have h₆ := Jn_add_le h₅ (contDiff_const (c := u φ)) 0
  simp only [he,Jn_const] at h₆
  rw [pow_one] at h₃
  exact h₆.trans ((add_le_add h₃ h₄).trans_eq (by ring))

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
