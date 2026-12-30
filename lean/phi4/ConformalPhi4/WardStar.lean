import ConformalPhi4.WardOrbit

/-! §9.3、§9.7 的零场估计。将 B6(i) 的九阶范数用于实际胞腔积分。 -/

open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS

open Flow Flow.FC Tiling Step ConformalPhi4.Lattice Classical
noncomputable section

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

/-- (h★/h) 的九次幂中去掉 ε^(9/4) 后的上界。 -/
def Plan.starCost (P : Plan N) := ((P.L:ℝ) / P.c)^9 * N.hi^(9/4:ℝ)

namespace Orbit

variable (O : Orbit P e)

theorem six_ge_two : 2 ≤ (6:ℕ) := by decide

theorem star_ratio :
    (referenceRadius P.L e / activityRadius P.c O.S.gbar)^9 ≤ P.starCost * e^(9/4:ℝ) := by
  have hl := zero_lt_one.trans P.L1
  have hg := O.S.pos
  have hc := P.cp
  have hstar : referenceRadius P.L e ≤ (P.L:ℝ) := by
    unfold referenceRadius
    exact (Real.rpow_le_rpow_of_exponent_le P.L1.le (by linarith [O.S.sm.range.2] : (3+e)/4 ≤ 1)).trans_eq (Real.rpow_one _)
  have hpow : (O.S.gbar^(1/4:ℝ))^9 = O.S.gbar^(9/4:ℝ) := by
    rw [← Real.rpow_mul_natCast hg.le]; congr 1; norm_num
  have he : referenceRadius P.L e / activityRadius P.c O.S.gbar =
      referenceRadius P.L e / P.c * O.S.gbar^(1/4:ℝ) := by
    unfold activityRadius
    rw [Real.rpow_neg hg.le]
    field_simp
  rw [he, mul_pow, hpow, Plan.starCost, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hl.le _) hc.le)
    (div_le_div_of_nonneg_right hstar hc.le) 9)
    (O.S.scales.upper_pow (by norm_num : (0:ℝ) ≤ 9/4)) (by positivity) (by positivity)

variable {i : ℕ} {X : Finset Blk} {Om : ℕ → Finset (Fin 3 → ℤ)}

/-- 两种输入范数的和，九阶损失用上面的标量界。 -/
def starInput (K : Activity 6 six_ge_two X) : ℝ≥0∞ :=
  zeroFieldNorm (referenceRadius P.L e) K +
    ENNReal.ofReal (P.starCost * e^(9/4:ℝ)) * fieldNorm (activityRadius P.c O.S.gbar) P.κ K

def average (i : ℕ) (K : Activity 6 six_ge_two X) (φ : Field 6 six_ge_two X) : ℂ :=
  ∫ ζ, K (restrictSmooth 6 six_ge_two X ζ + φ) ∂O.law i

/-- 规范平均的完整九阶零场界。 -/
theorem average_star (hX : IsPoly P.L i X) (K : Activity 6 six_ge_two X)
    (hK : O.starInput K ≠ ⊤) :
    (∀ φ, Integrable (fun ζ => K (restrictSmooth 6 six_ge_two X ζ + φ)) (O.law i)) ∧
    ContDiff ℝ 9 (O.average i K) ∧
    zeroFieldNorm (referenceRadius P.L e) (O.average i K) ≤
      ENNReal.ofReal (P.K₀ * 2^X.card) * O.starInput K := by
  have hle : zeroFieldNorm (referenceRadius P.L e) K +
      ENNReal.ofReal ((referenceRadius P.L e / activityRadius P.c O.S.gbar)^9) *
        fieldNorm (activityRadius P.c O.S.gbar) P.κ K ≤ O.starInput K :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal O.star_ratio) zero_le)
  obtain ⟨hi,hd,_,hn⟩ := (O.local_est i).taylorFluctuation i X hX K
    (ne_top_of_le_ne_top hK hle)
  exact ⟨hi,hd,hn.trans (mul_le_mul_of_nonneg_left hle zero_le)⟩

/-- 在体内，有限铺砌使用的胞腔场限制与全场完全相同。 -/
theorem cells_restrict (h : Levels P.L Om) (hX : IsPoly P.L i X)
    (hb : Bk Om (i+1) (X.image (up (L := P.L)))) (ξ : (O.noise i).Ω) :
    restrictSmooth 6 six_ge_two X (O.full i ξ) =
      restrictSmooth 6 six_ge_two X (O.scale i ((O.noise i).fs (O.bulk.cells Om i) ξ)) := by
  let Z := X.image (up (L := P.L))
  let S := (kids P.L (nb Z)).biUnion (O.noise i).nr
  have hl : ∀ l ∈ Z, l.lev = i+1 := fun l hl => (mem_act.1 (hb.sub hl)).1
  have hn (x) (hx : x ∈ X) : (O.noise i).nr x ⊆ S := subset_biUnion_of_mem _
    ((mem_kids P.odd (nb_lev hl)).2 (self_nb Z (mem_image_of_mem _ hx)))
  refine (O.full_restrict i ξ S hX.2 hn).trans (Eq.symm ?_)
  exact restrictSmooth_level_loc O.S.par (L := P.L) O.S.rg.hσ hX.2
    (fun x hx => Bulk.cells_bulk (B := O.bulk) h hb (mem_image_of_mem _ hx) ξ)

/-- 插入在物理光滑场上取实值时，kS 是规范平均在同一场上的限制。 -/
theorem kS_eq_average (h : Levels P.L Om) (hX : IsPoly P.L i X)
    (hb : Bk Om (i+1) (X.image (up (L := P.L)))) (K : Activity 6 six_ge_two X)
    (hK : O.starInput K ≠ ⊤) {w : Sm → ℝ}
    (hw : ∀ ψ, (w ψ : ℂ) = K (restrictSmooth 6 six_ge_two X (O.scale i ψ))) (φ : Sm) :
    (kS (O.bulk.N i) (O.bulk.cells Om i) w φ : ℂ) =
      O.average i K (restrictSmooth 6 six_ge_two X (O.scale i φ)) := by
  have hi := (O.average_star hX K hK).1 (restrictSmooth 6 six_ge_two X (O.scale i φ))
  rw [O.law_eq] at hi
  unfold average kS
  rw [O.law_eq, integral_map (O.full_meas i).aemeasurable hi.aestronglyMeasurable,
    ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  erw [hw, map_add, map_add, O.cells_restrict h hX hb]
  rfl

/-- 九阶零场方向喷射。对任意物理方向 f，在第 i 层用 h* 计量。 -/
theorem kS_star (h : Levels P.L Om) (hX : IsPoly P.L i X)
    (hb : Bk Om (i+1) (X.image (up (L := P.L)))) (K : Activity 6 six_ge_two X)
    (hK : O.starInput K ≠ ⊤) {w : Sm → ℝ}
    (hw : ∀ ψ, (w ψ : ℂ) = K (restrictSmooth 6 six_ge_two X (O.scale i ψ))) (f : Sm)
    (hf : ∀ x ∈ X, C2 x.pos (O.scale i f) ≤ referenceRadius P.L e) :
    ENNReal.ofReal (∑ j ∈ Finset.range 10,
      ‖iteratedDeriv j (fun t : ℝ => (kS (O.bulk.N i) (O.bulk.cells Om i) w (t • f) : ℂ)) 0‖ /
        j.factorial) ≤ ENNReal.ofReal (P.K₀ * 2^X.card) * O.starInput K := by
  obtain ⟨_,hd,hn⟩ := O.average_star hX K hK
  have hr : 0 < referenceRadius P.L e := Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _
  have hdg := diagonalJet_le_activityJet (directionNorm 6 six_ge_two X) hr hd
    0 (restrictSmooth 6 six_ge_two X (O.scale i f))
    (directionNorm_restrict_le _ hr.le hf) (n := 9) le_rfl
  simp only [O.kS_eq_average h hX hb K hK hw, map_smul]
  simp only [zero_add] at hdg
  exact hdg.trans hn

end Orbit
end
end ConformalPhi4.BMS
