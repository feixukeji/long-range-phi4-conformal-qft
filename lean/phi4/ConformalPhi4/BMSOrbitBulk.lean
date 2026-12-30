import ConformalPhi4.BMSOrbitExtraction
import ConformalPhi4.EstOf

/-! 抽取多项式的系数与局部性；临界轨道对应的体流数据。 -/
open Finset MeasureTheory
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Layers Classical
noncomputable section

private def BMeas (f : E3 → ℝ) := Measurable f ∧ ∃ M : ℝ, ∀ y, |f y| ≤ M

private theorem BMeas.mul {f : E3 → ℝ} (hf : BMeas f) (c : ℝ) :
    BMeas (fun x => c*f x) := by
  obtain ⟨h,M,hM⟩ := hf
  exact ⟨h.const_mul _, |c| * M, fun x => (abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _))⟩

private theorem BMeas.sub {f g : E3 → ℝ} (hf : BMeas f) (hg : BMeas g) :
    BMeas (fun x => f x - g x) := by
  obtain ⟨h,M,hM⟩ := hf
  obtain ⟨k,N,hN⟩ := hg
  exact ⟨h.sub k, M+N, fun x => (abs_sub _ _).trans (add_le_add (hM x) (hN x))⟩

private theorem BMeas.add {f g : E3 → ℝ} (hf : BMeas f) (hg : BMeas g) :
    BMeas (fun x => f x + g x) := by
  obtain ⟨h,M,hM⟩ := hf
  obtain ⟨k,N,hN⟩ := hg
  exact ⟨h.add k, M+N, fun x => (abs_add_le _ _).trans (add_le_add (hM x) (hN x))⟩

private theorem nice_poly {L : ℕ} {P : CPar} (hL : Odd L) (l : Blk) (a : E3 → Fin 6 → ℝ)
    (h : ∀ i, BMeas (fun y => a y i)) :
    (fld P L hL).Nice {l} ((fsp P L hL).loc l a) := by
  choose M hM using (fun i => (h i).2)
  have hp (i) : 0 ≤ M i := (abs_nonneg _).trans (hM i 0)
  apply FSp.loc_nice2 (show 0 ≤ ∑ i, M i from sum_nonneg fun i _ => hp i)
  exact ⟨fun i => (h i).1, fun y _ i => (hM i y).trans
    (single_le_sum (fun j _ => hp j) (mem_univ i))⟩

namespace Orbit
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)

theorem nice_fx (i : ℕ) (W : Finset Blk) {l : Blk} (hl : l.lev = 1) :
    O.fldO.Nice {l} (O.fx i W l) := by
  have h (k : ℕ) : BMeas (O.space.csec (O.D i) k W) := by
    refine ⟨covarianceSection_measurable (O.J i).D k W,
      ∫ z, ‖covariancePower P.L (scalingDimension e) (O.D i) k z‖, fun y => ?_⟩
    have hb := covarianceSection_bound (O.J i).D P.odd.pos k W y
    rw [Real.norm_eq_abs] at hb
    exact hb
  have hc : BMeas (fun _ => (0:ℝ)) := ⟨measurable_const,0,fun _ => (abs_zero).le⟩
  have hg (c : ℝ) (k : ℕ) := (h k).mul (c * (O.space.gL (O.realState i))^2)
  have hQ : O.fldO.Nice {l} (O.space.loc l (O.space.aQ (O.realState i) (O.D i) W)) := by
    apply nice_poly
    intro d
    fin_cases d
    · exact hg 36 2
    · exact (hg 48 3).sub ((hg 36 2).mul (6*(O.D i).Cp 0))
    · exact hc
    · exact hc
    · exact hc
    · exact (((hg 36 2).mul (3*((O.D i).Cp 0)^2)).sub ((hg 48 3).mul ((O.D i).Cp 0))).add (hg 12 4)
  let a := FSp.aR O.coord (O.law i) id (O.realState i) (O.D i) W
  have hr (x : Blk) (hx : x ∈ kids P.L {l}) : O.fldO.Nice {l} (O.space.loc x (fun _ => a x)) := by
    have hx' : O.fldO.Nice {x} (O.space.loc x (fun _ => a x)) :=
      nice_poly P.odd _ _ fun d => ⟨measurable_const, |a x d|, fun _ => le_rfl⟩
    have hu := Bulk.nice_up hx'
    rwa [(Bulk.kids_one P.odd hl).mp hx] at hu
  have he : O.fx i W l = O.space.Fl l (O.space.aQ (O.realState i) (O.D i) W) a := by
    funext φ
    exact if_pos hl
  rw [he]
  exact hQ.add (Fld.Nice.sum _ hr)

theorem nice_scale (i : ℕ) (x : Blk) {f : Sm → ℝ} (hf : O.fldO.Nice {x} f) :
    O.fldO.Nice {liftB i x} (fun φ => f (O.scale i φ)) := by
  refine ⟨?_,hf.meas.comp (scl_meas _ _),?_⟩
  · intro φ ψ he
    apply hf.loc
    intro y hy
    rw [mem_singleton.mp hy, ← map_sub]
    have hx := he _ (mem_singleton_self _)
    change pn O.S.par P.L (liftB i x) _ = 0 at hx
    change pn O.S.par P.L x _ = 0
    rw [pn_apply] at hx ⊢
    unfold scale
    rw [lv_comp _ P.odd.pos]
    exact hx
  · intro φ T
    simp only [map_add]
    exact hf.sm (O.scale i φ) ((O.scale i).comp T)

theorem nice_F1 (W : Finset Blk) (l : Blk) : O.fldO.Nice {l} (O.F1 W l) := by
  by_cases h : l.lev = 0
  · unfold F1
    simp only [if_pos h]
    exact Fld.nice_const _ _
  · have he : liftB (l.lev-1) (blockAtLayer 1 l) = l :=
      Blk.ext (by change l.lev-1+1 = l.lev; omega) rfl
    have h₁ := O.nice_scale (l.lev-1) (blockAtLayer 1 l)
      (O.nice_fx (l.lev-1) (W.image (blockAtLayer 1)) rfl)
    rw [he] at h₁
    unfold F1
    simp only [if_neg h]
    exact h₁.sub (Fld.nice_const _ _)

def bulk : Bulk O.fldO where
  N := O.noise
  V := O.V
  Vt := O.Vt
  F0 := O.F0
  F1 := O.F1
  K := O.K
  nice_V x := O.nice_fineV _ x
  nice_Vt x := O.nice_fineT _ x
  nice_F1 := O.nice_F1
  flow := O.flow

theorem fn_lift (i : ℕ) {W : Finset Blk} (hW : ∀ x ∈ W, x.lev = 1)
    {l : Blk} (hl : l.lev = 1) (φ : Sm) :
    O.bulk.Fn (liftX i W) (liftB i l) φ = O.fx i W l (O.scale i φ) := by
  change O.F0 _ _ + O.F1 _ _ _ = _
  rw [O.F0_lift i hW hl, O.F1_lift i hW hl, add_sub_cancel]

theorem E0_lift (i : ℕ) {l : Blk} (hl : l.lev = 1) :
    O.bulk.E0 (liftB i l) = FSp.E0 O.coord (O.law i) id (O.realState i) (O.D i) l := by
  rw [Bulk.E0, sm_map P.odd.pos, sum_image (injX i).injOn, FSp.E0, if_pos hl]
  exact sum_congr rfl fun W hW => O.F0_lift i (leveled_small hl hW) hl

end Orbit
end
end ConformalPhi4.BMS
