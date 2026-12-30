import ConformalPhi4.WardMassCell

/-! The part of a block differential left after removing the two
cell integrals. In the mixed norm the error on the box is quadratic. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling Classical FSp BMS.Reality BMS.Projection EndPoint BMS.Wick Volume
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {X : Finset Blk} {U : PairPlan P}
  (F : Dynamics.Frame A g m C B)

variable {x : A.Tangent} (hx : ‖x‖ ≤ 1/10)

lemma share_star {v : Data A} (hv : ∀ X, Regular (v X)) (y : Blk) :
    Volume.star A 0 0 (share A y v) ≤ Volume.star A 0 0 v := by
  unfold Volume.star globalZeroNorm
  refine polymerNorm_mono_poly fun Y hY => ?_
  by_cases hy : y ∈ Y
  · obtain ⟨k,hk⟩ := hv Y
    have hn : 1 ≤ (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY.1.1
    have ht : ‖(Y.card:ℝ)⁻¹‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ hn
    rw [show share A y v Y = fun φ => ((Y.card:ℝ)⁻¹ : ℝ) • v Y φ from funext fun _ => if_pos hy,← hk]
    exact (fieldJet_smul_le (Y.card:ℝ)⁻¹ k A.S.rg.t 0).trans
      (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr ht))
  rw [show share A y v Y = fun _ => 0 from funext fun _ => if_neg hy]
  simp [zeroFieldNorm]

def qCap (P : Plan N) := qPrice P (P.CL*P.A^2) + 1

lemma qCap_pos (P : Plan N) : 0 < qCap P := by
  have := P.Cp
  unfold qCap qPrice; positivity

include F hx in
lemma star_differential (n : ℕ) :
    Volume.star A 0 0 (dotK A g m n x) ≤ ENNReal.ofReal (qCap P * ε^2) := by
  let d := D.center P.L ε
  have hp := P.Cp
  have ha := A.S.pos
  have he := A.S.small.range.1
  have hQ : Volume.star A 0 0 (dotQ A g m n x) ≤ ENNReal.ofReal (qPrice P (P.CL*d^2)) := by
    rw [qPrice,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat,ENNReal.ofReal_mul (by positivity)]
    refine pairs_cost P.odd.pos (a := fun Y => zeroFieldNorm A.S.rg.t (dotQ A g m n x Y)) ?_ ?_
    · intro Y hy hc
      refine mul_le_mul ?_ (F.critical.dotQ_local hy F.small hx n).2 zero_le zero_le
      rw [Fill.weight_base,Fill.base,Real.rpow_zero,one_mul]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (one_le_pow₀ P.L1.le) hc)
    intro Y hy
    simp [dotQ_off A g m n x (X := Y) (.inr hy),zeroFieldNorm]
  have hR : Volume.star A 0 0 (dotR A x).val ≤ ENNReal.ofReal (ε^2) := by
    have hn : ‖dotR A x‖ ≤ A.S.rg.r := by
      unfold dotR
      erw [norm_smul,Real.norm_of_nonneg A.S.rg.rp.le]
      exact mul_le_of_le_one_right A.S.rg.rp.le ((norm_snd_le x.2).trans
        ((norm_snd_le x).trans (hx.trans (by norm_num))))
    have hr : A.S.rg.r ≤ ε^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge he (A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)) (by norm_num)
    have h := ENNReal.ofReal_le_ofReal (hn.trans hr)
    rw [A.S.rg.norm_rem] at h
    exact (le_max_right _ _).trans h
  have hh : qPrice P (P.CL*d^2) ≤ qPrice P (P.CL*P.A^2) * ε^2 := by
    have hd : d ≤ P.A*ε := A.S.range.2
    calc
      _ ≤ qPrice P (P.CL*(P.A*ε)^2) := by unfold qPrice; gcongr
      _ = _ := by rw [mul_pow,qPrice,qPrice]; simp only [mul_assoc]
  have ht : 0 ≤ qPrice P (P.CL*P.A^2) := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)
    (mul_nonneg (sq_nonneg _) (mul_nonneg hp.le (sq_nonneg _)))
  have eq : qCap P * ε^2 = qPrice P (P.CL*P.A^2) * ε^2 + ε^2 := by
    exact (add_mul _ 1 _).trans (congrArg (_ + ·) (one_mul _))
  rw [eq,ENNReal.ofReal_add (mul_nonneg ht (sq_nonneg _)) (sq_nonneg _)]
  refine le_trans ?_ (add_le_add (hQ.trans (ENNReal.ofReal_le_ofReal hh)) hR)
  unfold Volume.star globalZeroNorm
  refine (polymerNorm_mono_poly ?_).trans (polymerNorm_add_le _ _ _ _ _)
  intro Y _
  obtain ⟨q,hq⟩ := F.critical.dotQ_regular n x Y
  obtain ⟨r,hr⟩ := dotR_regular A x Y
  simp only [dotK,Pi.add_apply,← hq,← hr]
  exact fieldJet_add_le q r _ _

lemma Budget.plus {w v : Data A} {a b : ℝ} (hw : Budget A X w a) (hv : Budget A X v b) :
    Budget A X (w+v) (a+b) := by
  obtain ⟨y,hy⟩ := hw.region.1.1
  obtain ⟨p,hp,ha⟩ := hw.vector hy
  obtain ⟨q,hq,hb⟩ := hv.vector hy
  have he : (p+q).val = w+v := by rw [Submodule.coe_add,hp,hq]
  have hs := Anchored.spec (p+q)
  have hc := ENNReal.ofReal_le_ofReal ((combined_add p q).trans (add_le_add ha hb))
  rw [combined_eq,he] at hc
  refine ⟨hw.region,⟨he ▸ hs.support,?_,he ▸ hs.regular⟩,add_nonneg hw.nn hv.nn,hc⟩
  intro Y hn φ
  rw [Pi.add_apply,Pi.add_apply,hw.mark.2.1 Y hn,hv.mark.2.1 Y hn,zero_add]

def baseError (P : Plan N) := ((P.CL + P.A)*P.A^2 + 1) * fillPrice P {Δ₀}

lemma baseError_pos (P : Plan N) : 0 < baseError P := by
  exact mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg (add_nonneg P.Cp.le P.Ap.le) (sq_nonneg _)) one_pos) (fill_pos P {Δ₀})

include F in
lemma correction_budget {k : Family A} {n : ℕ} (hk : values k = A.bulkInput g m n)
    {v : ∀ i, BMS.Field A.S.rg.σ A.S.rg.hσ {i} → ℂ}
    (hv : BMS.Unit.Good {Δ₀} A.S.rg.h A.S.rg.t v) :
    Budget A {Δ₀} (BMS.Unit.correction P.L v k {Δ₀}) (baseError P*ε^2) := by
  have hu := F.critical.unit_rates F.small.1.1 n
  rw [← hk] at hu
  have hX : IsPoly P.L 0 {Δ₀} := single_poly _ rfl
  have hs : SupportedOnPolymers P.L 0 (fun X => k X) := by
    change SupportedOnPolymers P.L 0 (values k)
    rw [hk]; exact stepInputK_supported _ (F.critical.adm n).support
  have he := A.S.small.range.1
  have := P.Ap
  have := P.Cp
  have hp := baseError_pos P
  have hf := fill_pos P {Δ₀}
  have h₁ := Fill.correction_any hv P.odd hs hX A.radius_pos.le
    (.inl rfl) (q := some P.κ) (by simpa using P.κp.le) (by unfold unitField; positivity)
    (by linarith [F.units.1]) hu.1
  have h₂ := Fill.correction_any hv P.odd hs hX (zero_le_one.trans A.ref_one)
    (.inr rfl) (q := none) (by simp) (by unfold unitStar; positivity)
    (by linarith [F.units.2]) hu.2
  refine ⟨hX,⟨BMS.Unit.correction_support hX hs,fun Y hy => BMS.Unit.correction_off hy,
    hv.correction_regular⟩,by positivity,max_le (h₂.trans ?_)
    ((mul_le_mul_of_nonneg_left h₁ zero_le).trans ?_)⟩
  · rw [← ENNReal.ofReal_mul (by unfold unitStar; positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [unitStar,mul_right_comm,baseError]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      hf.le) (sq_nonneg _)
  rw [← ENNReal.ofReal_mul (by unfold unitField; positivity),← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (ε^2),baseError]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((show unitField P ε ≤ 1 by linarith [F.units.1]).trans
      (le_add_of_nonneg_left (by positivity))) hf.le) (sq_nonneg _)

def shareCap (P : Plan N) := max (qCap P) (qPrice P P.CL + 1)

lemma shareCap_pos (P : Plan N) : 0 < shareCap P := (qCap_pos P).trans_le (le_max_left _ _)

include F hx in
lemma share_budget (n : ℕ) :
    Budget A {Δ₀} (share A Δ₀ (dotK A g m n x)) (shareCap P * ε^2) := by
  have hreg := F.critical.dotK_regular n x
  have hs := share_supported (dotK_support A g m n x) hreg Δ₀
  have hp := shareCap_pos P
  refine ⟨single_poly _ rfl,hs,by positivity,max_le ?_ ?_⟩
  · exact (share_star hreg _).trans ((F.star_differential hx n).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))))
  have hL := (share_large hreg Δ₀).trans (F.critical.dotK_large F.small hx n)
  refine (mul_le_mul_of_nonneg_left hL zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _),mul_comm (ε^2)]
  apply ENNReal.ofReal_le_ofReal
  have he := A.S.small.range.1
  have hc := P.Cp
  have h : D.center P.L ε ^ (1/2:ℝ) ≤ 1 :=
    Real.rpow_le_one A.S.pos.le (A.S.range.2.trans F.small.1.1) (by norm_num)
  have hr : A.S.rg.r ≤ ε^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge he (A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)) (by norm_num)
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (sq_nonneg _)
  exact add_le_add (by unfold qPrice; gcongr; exact mul_le_of_le_one_right hc.le h)
    ((div_le_one (by positivity : 0 < ε^2)).mpr hr)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
