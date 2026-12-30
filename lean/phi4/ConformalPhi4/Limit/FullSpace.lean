import ConformalPhi4.Limit.Defect

/-! 物理坐标中上端的全部项，和仍写成裸观测量的下端。空间窗极限只使用
连通期望的三个加权可积性条件。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff

def bareInfrared (D : DCutoff) (Δ Λ s α : ℝ) (b : R3) (f : Test) (r : ResponseFields) :=
  1/2 * (s^(2*Δ) * D.u 0) * (∫ x, coeff α (Λ⁻¹ • b) (euclid x) * r.H x) -
    1/2 * (∫ p : E3 × E3, endKernel D Δ Λ s (coeff α b) p.1 p.2 * r.Q p) -
    lowerSource D Δ Λ s α b f r.V

variable {s Δ Λ : ℝ} {D : DCutoff} {r : ResponseFields}
  {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {n m : ℕ} {f : Test} {ν : Law} {α : ℝ} {b : R3}

theorem expand_window (D : DCutoff) (hd : 1 ≤ 2*Δ) (hs : 0 < s) (ht : s ≤ 1)
    (hl : 0 < Λ) (hr : RegularFields r) (hi : Tails r s) (f : Test) (α : ℝ) (b : R3) :
    Tendsto (fun l => windowLocal D hd hs.le Λ (radius_pos l) α b r -
      lowerSource D Δ Λ s α b f r.V) atTop
      (𝓝 ((∫ x, coeff α b x * defectPoint D Λ r x) + bareInfrared D Δ Λ s α b f r)) := by
  have hn := expand_sigma α (Λ⁻¹ • b) hr.act.1 hi.act
  have hh := expand_sigma α (Λ⁻¹ • b) hr.diag.1 hi.diag
  have hk := expand_kernel hd hs ht α b D Λ hr.pair.1 hi.pair
  have h₁ := pair_sym D Δ Λ hs ht hr hi α b
  have h₂ := pair_sym D Δ Λ hs le_rfl hr hi α b
  simp only [sub_mul,integral_sub h₁.1 h₂.1,h₁.2] at hk
  rw [← pair_defect D Δ hs ht hr hi hl α b,bareInfrared]
  have H := ((hn.add (hh.const_mul (1/2 * (s^(2*Δ)*D.u 0)))).add
    (hk.const_mul (1/2))).sub_const (lowerSource D Δ Λ s α b f r.V)
  convert! H using 2
  ring

theorem WindowEquation.full (hw : WindowEquation A n m f r ν α b)
    (hr : RegularFields r) (hi : Tails r (lowerScale P.L n m)) :
    let Δ := BMS.scalingDimension ε
    let Λ := (P.L:ℝ)^n
    response ν f (direction Δ α b f) =
      (∫ x, coeff α b x * defectPoint D Λ r x) +
        bareUpper D Δ Λ (coeff α b) f r.V + bareInfrared D Δ Λ (lowerScale P.L n m) α b f r := by
  intro Δ Λ
  have hl : 0 < Λ := pow_pos (zero_lt_one.trans P.L1) n
  have h := expand_window D (dim_lower A) (lowerScale_pos P.odd.pos n m)
    (lowerScale_le P.odd.pos n m) hl hr hi f α b
  have he : response ν f (direction Δ α b f) - bareUpper D Δ Λ (coeff α b) f r.V =
      (∫ x, coeff α b x * defectPoint D Λ r x) + bareInfrared D Δ Λ (lowerScale P.L n m) α b f r := by
    refine tendsto_nhds_unique tendsto_const_nhds (h.congr' ?_)
    filter_upwards [radius_top.eventually hw] with l he
    rw [he (radius_pos l)]; ring
  linarith only [he]

end
end ConformalPhi4.Limit
