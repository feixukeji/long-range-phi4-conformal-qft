import ConformalPhi4.BMSOrbitLocal

/-! B11 的抽取稳定性，保留物理坐标的半径和因子 4。 -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS.Orbit
open Flow Flow.FC Tiling Layers Classical
noncomputable section

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)

def perturb (i : ℕ) (l : Blk) (z : Finset Blk → ℂ) (ψ : Field O.S.rg.σ O.S.rg.hσ {l}) :=
  Complex.exp (-coarsePotential P.L e (O.D i) (O.x i).g (O.x i).m ψ -
    ∑ W ∈ sm P.L l, -z (liftX i W) *
      (stepF₀ P.L e (O.D i) (O.law i) (O.x i) W l +
       stepF₁ P.L e (O.D i) (O.law i) (O.x i) W l ψ))

theorem perturb_smooth (i : ℕ) (l : Blk) (z : Finset Blk → ℂ) :
    ContDiff ℝ 9 (O.perturb i l z) := by
  unfold perturb
  apply ContDiff.cexp
  apply ContDiff.sub
  · exact ((O.trace_one l).potential_smooth MeasurableSet.univ _ _ _).neg
  · apply ContDiff.sum
    intro W _
    exact contDiff_const.mul (contDiff_const.add ((O.trace_one l).extract_smooth
      (O.J i).D P.odd _ W _))

theorem perturb_eq (i : ℕ) {l : Blk} (hl : l.lev = 1) (z : Finset Blk → ℂ) (φ : Sm) :
    O.perturb i l z (O.fieldAt {l} (O.scale (i+1) φ)) =
    Complex.exp (((-∑ x ∈ kids P.L {liftB i l}, O.bulk.Vt x φ : ℝ) : ℂ) +
      ∑ W ∈ sm P.L (liftB i l), z W * (O.bulk.Fn W (liftB i l) φ : ℂ)) := by
  have hkid : kids P.L {liftB i l} = liftX i (kids P.L {l}) := by
    rw [← image_singleton (f := liftB i)]
    exact kids_map i _ (by simpa using hl)
  have hh (x : Blk) (hx : x ∈ kids P.L {l}) : x.lev = 0 := by
    have h := congrArg Blk.lev ((Bulk.kids_one P.odd hl).mp hx)
    simp only [up,hl] at h
    omega
  have hsum : (∑ x ∈ kids P.L {liftB i l}, O.bulk.Vt x φ) =
      ∑ x ∈ kids P.L {l}, O.fineT i x (O.scale i φ) := by
    rw [hkid, sum_image (inj i).injOn]
    exact sum_congr rfl fun x hx => O.Vt_lift i (hh x hx) φ
  rw [O.lv_next, hsum, sm_map P.odd.pos, sum_image (injX i).injOn, Complex.ofReal_neg]
  unfold perturb
  erw [O.coarse_eq i hl]
  congr 1
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun W hW => ?_
  rw [O.fn_lift i (leveled_small hl hW) hl,O.f0_eq]
  erw [O.f1_eq i W hl]
  rw [Complex.ofReal_sub, add_sub_cancel, neg_mul, neg_neg]

theorem B11 (a : Blk) (ha : 1 ≤ a.lev) (z : Finset Blk → ℂ)
    (hz : ∀ W ∈ sm P.L a, ‖z W‖ ≤ P.radius e) (φ f : Sm) (hf : O.fldO.p a f ≤ 1) :
    JetK.J (fun s : ℝ => Complex.exp (((-∑ x ∈ kids P.L {a}, O.bulk.Vt x (φ+s • f) : ℝ) : ℂ) +
      ∑ W ∈ sm P.L a, z W * (O.bulk.Fn W a (φ+s • f) : ℂ))) 0 ≤ 4 * O.fldO.G a φ := by
  obtain ⟨i,l,rfl,hl⟩ : ∃ (i : ℕ) (l : Blk), a = liftB i l ∧ l.lev = 1 :=
    ⟨a.lev-1,blockAtLayer 1 a,Blk.ext (by change a.lev = a.lev-1+1; omega) rfl,rfl⟩
  have hlev : (liftB i l).lev = i+1 := by simp [liftB,hl]
  have hdir : C2 l.pos (O.scale (i+1) f) ≤ O.S.rg.h := by
    have h := local_direction O.S.par (L := P.L) (x := liftB i l) hf
    rw [hlev] at h
    exact h
  have hb : fieldNorm O.S.rg.h P.κ (O.perturb i l z) ≤ 4 := by
    refine (O.extraction_stable i l hl).2 (fun W => -z (liftX i W)) (fun W hW => ?_)
    rw [norm_neg]
    apply le_trans _ O.radius_le
    exact hz _ ((sm_map P.odd.pos i l).symm ▸ mem_image_of_mem _ hW)
  have hg : largeReg P.κ (O.fieldAt {l} (O.scale (i+1) φ)) = O.fldO.G (liftB i l) φ := by
    have h := largeReg_level O.S.par P.odd O.S.rg.hσ (X := {liftB i l}) (j := i+1)
      (by simpa using hlev) φ
    erw [prod_singleton,largeReg_restrictSmooth,prod_singleton] at h
    unfold fieldAt
    erw [largeReg_restrictSmooth,prod_singleton]
    exact h
  have hj := jet_restrict (O.perturb_smooth i l z) O.hpos (O.scale (i+1) φ)
    (O.scale (i+1) f) (by simpa using hdir)
  have hjet := hj.trans ((fieldJet_le_fieldNorm_mul _ _ _ _).trans
    (mul_le_mul_of_nonneg_right hb zero_le))
  have heq : (fun s : ℝ => Complex.exp (((-∑ x ∈ kids P.L {liftB i l},
      O.bulk.Vt x (φ+s • f) : ℝ) : ℂ) +
      ∑ W ∈ sm P.L (liftB i l), z W * (O.bulk.Fn W (liftB i l) (φ+s • f) : ℂ))) =
      fun s : ℝ => O.perturb i l z (O.fieldAt {l} (O.scale (i+1) φ+s • O.scale (i+1) f)) := by
    funext s
    rw [← map_smul, ← map_add, O.perturb_eq i hl]
  have hp := O.fldO.G_pos (liftB i l) φ
  rw [heq]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * O.fldO.G (liftB i l) φ)).mp
  rw [ENNReal.ofReal_mul (by norm_num), ← hg, show ENNReal.ofReal 4 = 4 by norm_num]
  exact hjet

end
end ConformalPhi4.BMS.Orbit
