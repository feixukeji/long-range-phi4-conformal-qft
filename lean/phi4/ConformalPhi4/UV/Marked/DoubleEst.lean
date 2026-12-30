import ConformalPhi4.UV.Marked.Twice

/-! 双倍调节子不改变体变换，插入的收缩参数也可沿用。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Fld
attribute [local irreducible] Dg
variable {L : ℕ} {F : Fld Sm L}
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}

lemma grow (F : Fld Sm L) (x : Blk) (φ : Sm) : F.G x φ ≤ (twice F).G x φ :=
  Real.exp_le_exp.mpr (le_add_of_nonneg_right (F.Q_nonneg x φ))

lemma grow_joint (F : Fld Sm L) (x : Blk) (ζ φ : Sm) : F.Gh x ζ φ ≤ (twice F).Gh x ζ φ :=
  Real.exp_le_exp.mpr (add_le_add (add_le_add (add_le_add
    (le_add_of_nonneg_right (F.Q_nonneg x _)) (le_add_of_nonneg_right (F.Q_nonneg x _)))
    (le_add_of_nonneg_right (F.Q_nonneg x _))) le_rfl)

lemma grow_bd {X : Finset Blk} {a : Sm → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : F.Bd X a b) :
    (twice F).Bd X a b :=
  ⟨nice_double h.1,fun φ f hf => (h.2 φ f hf).trans (mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ => (F.G_pos _ _).le) (fun x _ => grow F x φ)) hb)⟩

lemma Fluct.full (h : Fluct O) (i : ℕ) :
    (doubleNoise (O.noise i)).RegBound fun X φ =>
      2^X.card * ∏ z ∈ X.image (up (L := P.L)), (twice O.fldO).G z φ := by
  intro X hx φ
  obtain ⟨hi,hb⟩ := h.half i X hx φ
  refine ⟨hi,hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  simp only [Fld.G,← Real.exp_sum,Real.exp_le_exp]
  exact sum_le_sum fun z _ => half_le_self ((twice O.fldO).Q_nonneg z φ)

theorem Fluct.est (h : Fluct O) (H : Ready W w e) :
    (doubleBulk O.bulk).Est (P.bulkCoeff * e^(1/2:ℝ)) (P.bulkCoeff * e^(1/4:ℝ)) (P.radius e) := by
  have hu := O.est H.unit
  refine ⟨h.full,hu.B3,fun x ζ φ f hf => (hu.B4 x ζ φ f hf).trans ?_,
    fun l hl z hz φ f hf => (hu.B11 l hl z hz φ f hf).trans ?_,hu.B12,fun i X hx h8 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (grow_joint _ _ _ _) H.tree.s156.p_nonneg
  · exact mul_le_mul_of_nonneg_left (grow _ _ _) (by norm_num : (0:ℝ) ≤ 4)
  exact grow_bd H.tree.s156.κ_nonneg (hu.K_small i X hx h8)

theorem Fluct.estT (h : Fluct O) (H : Ready W w e) :
    (doubleBulk O.bulk).EstT P.lam P.T := by
  have ht := O.estT H.unit H.vacuum
  refine ⟨ht.lam_pos,ht.lam_le,ht.K₀_ge,ht.scale,fun x => ?_,h.half,
    fun i Z hz h8 Y hy hY l hl φ f hf => (ht.B23 i Z hz h8 Y hy hY l hl φ f hf).trans ?_,
    ht.Vt0⟩
  · change O.fldO.Q x 0 + O.fldO.Q x 0 = 0
    rw [O.Q0,add_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sum_le_sum fun x _ =>
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (O.fldO.Q_nonneg x φ)) zero_le_two))
    (zero_le_one.trans ht.K₀_ge)

lemma double_reg_zero (O : Orbit P e) (W : Thresholds P) (Λ : Finset Blk) :
    (doubleBulk O.bulk).Reg W.C₁ Λ 0 := by
  intro x hx hn f hf
  have he : (twice O.fldO).G x 0 = O.fldO.G x 0 := by
    simp only [G,twice,O.Q0,add_zero]
  rw [he]
  exact O.reg_zero W Λ x hx hn f hf

end
end ConformalPhi4.Flow.FC.UV.Marked
