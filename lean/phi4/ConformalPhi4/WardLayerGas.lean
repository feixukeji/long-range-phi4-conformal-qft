import ConformalPhi4.WardTerminalValue
import ConformalPhi4.BMSLayerPolymers

/-! 同一层的有限区域上，直接用原生聚合物权和零场九阶界。 -/
open Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Step Tiling ConformalPhi4.Lattice Classical
noncomputable section

theorem value_le_zero {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    (K : Field σ hσ X → ℂ) (h : ℝ) : ENNReal.ofReal ‖K 0‖ ≤ zeroFieldNorm h K := by
  have hs : ENNReal.ofReal ‖K 0‖ ≤ sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ 0 K 0) := by
    unfold sharp
    have hsup := le_iSup (fun f : Fin 0 → {u : Field σ hσ X // directionNorm σ hσ X u ≤ 1} =>
      ENNReal.ofReal ‖iteratedFDeriv ℝ 0 K 0 (fun i => (f i).val)‖) (fun i => Fin.elim0 i)
    simpa only [iteratedFDeriv_zero_apply] using hsup
  refine hs.trans ?_
  unfold zeroFieldNorm fieldJet activityJet
  have ha := single_le_sum
    (f := fun n => ENNReal.ofReal (h ^ n / n.factorial) *
      sharp (directionNorm σ hσ X) (iteratedFDeriv ℝ n K 0))
    (fun _ _ => zero_le) (show 0 ∈ range 10 by decide)
  simpa using ha

theorem uniform_degree {L i : ℕ} (hL : 0 < L) {Λ : Finset Blk} (hΛ : ∀ x ∈ Λ, x.lev = i)
    (x : Blk) (hx : x ∈ Λ) : (Λ.filter (Tch L x)).card ≤ 27 := by
  have hs : Λ.filter (Tch L x) ⊆ (box x.pos 1).image (Blk.mk i) := by
    intro y hy
    obtain ⟨hy,ht⟩ := mem_filter.mp hy
    have h₁ : x = ⟨i,x.pos⟩ := Blk.ext (hΛ x hx) rfl
    have h₂ : y = ⟨i,y.pos⟩ := Blk.ext (hΛ y hy) rfl
    rw [h₁,h₂] at ht
    refine mem_image.mpr ⟨y.pos, mem_box.mpr (fun k => ?_), h₂.symm⟩
    rw [abs_sub_comm]
    exact (tch_same hL i _ _).mp ht k
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_box]; norm_num))

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

/-- 零场体活动度的统一系数。 -/
def Plan.zeroCoeff (P : Plan N) := P.CL * N.hi^2 + P.A * N.hi^(11/4-ηB:ℝ)

theorem Plan.zeroCoeff_pos (P : Plan N) : 0 < P.zeroCoeff := by
  have := P.Cp
  have := P.Ap
  have := N.hi_pos
  unfold zeroCoeff
  positivity

namespace Orbit
variable (O : Orbit P e)

lemma zero_cost :
    P.CL * O.S.gbar^2 + P.A * O.S.gbar^(11/4-ηB:ℝ) ≤ P.zeroCoeff * e^2 := by
  have he := O.S.sm.range.1
  have ht : e ≤ 1 := O.S.sm.range.2.trans (by norm_num)
  have hq : O.S.gbar^2 ≤ N.hi^2 * e^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ O.S.pos.le O.S.upper _
  have hpow : e^(11/4-ηB:ℝ) ≤ e^2 := by
    rw [← Real.rpow_natCast e 2]
    exact Real.rpow_le_rpow_of_exponent_ge he ht (by norm_num [ηB])
  have hr := (O.S.scales.upper_pow (by norm_num [ηB] : (0:ℝ) ≤ 11/4-ηB)).trans
    (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg N.hi_pos.le _))
  refine (add_le_add (mul_le_mul_of_nonneg_left hq P.Cp.le)
    (mul_le_mul_of_nonneg_left hr P.Ap.le)).trans_eq ?_
  unfold Plan.zeroCoeff
  ring

theorem zero_polymer (he : P.A*e ≤ 1) (i : ℕ) :
    polymerNorm P.L i 0 (fun X => ENNReal.ofReal |O.bulk.K X 0|) ≤
      ENNReal.ofReal (P.zeroCoeff * e^2) := by
  let t := referenceRadius P.L e
  let a := fun Y => zeroFieldNorm t (O.qV i Y)
  let b := fun Y => zeroFieldNorm t ((O.x i).R Y)
  let c := fun Y => ENNReal.ofReal |O.kReal i Y 0|
  have eq := polymerNorm_blockAtLayer (i := i) (j := 0) P.odd.pos 0
    (n := fun X => ENNReal.ofReal |O.bulk.K X 0|) (n' := c)
    (fun X hx => by
      change ENNReal.ofReal |O.K X 0| = _
      rw [O.K_poly hx,map_zero])
  rw [eq]
  have hb (Y) : c Y ≤ a Y + b Y := by
    have hz : O.kNorm i Y 0 = O.qV i Y 0 + (O.x i).R Y 0 := by
      unfold kNorm
      rw [map_zero]
      rfl
    have h₁ := Complex.abs_re_le_norm (O.kNorm i Y 0)
    refine (ENNReal.ofReal_le_ofReal h₁).trans ?_
    rw [hz]
    refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact add_le_add (value_le_zero _ _) (value_le_zero _ _)
  have hq := ((O.local_est i).qBound 0 _ _ _ (O.coupling6 he i) (O.adm i).kernels).2
  have hr := (O.adm i).zeroActivity
  have h₁ := polymerNorm_mono_poly (L := P.L) (j := 0) (p := 0) (v := a+b) (fun Y _ => hb Y)
  refine (h₁.trans (polymerNorm_add_le _ _ _ _ _)).trans ((add_le_add hq hr).trans ?_)
  have hp := O.S.pos
  have hc := P.Cp
  have ha := P.Ap
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal O.zero_cost

end Orbit
end
end ConformalPhi4.BMS
