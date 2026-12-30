import ConformalPhi4.Point.FullRatio

/-! 固定 m 时全带平移的调节子、方向范数和零场 Taylor 界。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Volume EndPoint Classical FSp
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B M : ℝ} {A : D.Dynamics P ε} {X Y : Finset Blk} {r n m : ℕ}
  {f : Test} {u : Data A}

def bandMass (P : Plan N) (m : ℕ) (M : ℝ) := ((P.L:ℝ)^m)^2 * M

lemma bandMass_nn (P : Plan N) (m : ℕ) (hM : 0 ≤ M) : 0 ≤ bandMass P m M :=
  mul_nonneg (sq_nonneg _) hM

variable (hf : BoundedTest 1 M f) (hr : (P.L:ℝ)^m+2 ≤ (r:ℝ))

include hf in
lemma full_bound (A : D.Dynamics P ε) (n m : ℕ)
    (a : Fin 3 → ℕ) (ha : a ∈ mi 6) (y : E3) :
    |(pa a (allShift A n m f) : E3 → ℝ) y| ≤ D.massD [] * bandMass P m M := by
  have h := hf.2.2 a ha
  simp_rw [pa_wd] at h
  rw [pa_wd]
  have hb := (inv_le_one_of_one_le₀ (one_le_pow₀ P.L1.le (n := m))).trans
    (one_le_pow₀ P.L1.le (n := n))
  refine (smear_bound D (dimension_low A) (inv_pos.mpr (scale_pos A m)) hb
    (dim_upper A) (wd a) hf.2.1 h y).trans ?_
  rw [Real.inv_rpow (scale_pos A m).le,← Real.rpow_neg (scale_pos A m).le,
    bandMass,mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hf.2.1) (D.massD_nonneg _)
  rw [← Real.rpow_natCast (n := 2) (x := (P.L:ℝ)^m)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ P.L1.le)
    (by push_cast; linarith [dimension_low A])

include hf in
theorem full_qI (A : D.Dynamics P ε) (n m : ℕ)
    (x : Blk) (a : Fin 3 → ℕ) (ha : a ∈ mi 6) :
    qI x (pa a) (allShift A n m f) ≤ (D.massD [] * bandMass P m M)^2 := by
  unfold qI
  have hc : IntegrableOn (fun _ => (D.massD [] * bandMass P m M)^2) (cb x) :=
    integrableOn_const (by simp [cb_vol])
  refine (integral_mono (sq_int x _) hc (fun y => (sq_le_sq.mpr ?_))).trans_eq ?_
  · exact (full_bound hf A n m a ha y).trans (le_abs_self _)
  · simp [Measure.real]

include hf in
theorem full_off (A : D.Dynamics P ε) (n m : ℕ)
    {x : Blk} (hx : x.lev = 0) (hn : x ∉ blocks r) (a : Fin 3 → ℕ)
    (hr : (P.L:ℝ)^m+2 ≤ (r:ℝ)) :
    qI x (pa a) (allShift A n m f) = 0 := by
  let S := {z : E3 | (P.L:ℝ)^m+1 < ‖z‖}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_id.norm
  have hz : ∀ z ∈ S, (allShift A n m f : E3 → ℝ) z = 0 := by
    intro z h
    change (P.L:ℝ)^m+1 < ‖z‖ at h
    rw [allShift_value]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    by_cases hy : (f ∘ euclid) y = 0
    · exact mul_eq_zero_of_left hy _
    have hy' := Metric.mem_closedBall.mp (hf.1 (subset_tsupport f hy))
    rw [dist_zero_right] at hy'
    have hy'' : ‖y‖ ≤ ‖euclid y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (euclid y) i
    have ht := norm_add_le (z-y) y
    rw [sub_add_cancel] at ht
    exact mul_eq_zero_of_right _ (allBand_support A n m _ (by linarith))
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (cb_meas x)] with y hy
  change (pa a (allShift A n m f) : E3 → ℝ) y ^ 2 = 0
  rw [pa_loc hS a hz y ?_,zero_pow (by decide : 2 ≠ 0)]
  change (P.L:ℝ)^m+1 < ‖y‖
  by_contra! h
  apply hn
  rw [show x = Blk.mk 0 x.pos from Blk.ext hx rfl]
  refine mem_blocks.mpr fun i => ?_
  have hv : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
  have hb := abs_le.mp (mem_cube.mp (cb_sub_cube hy) i)
  have ht : |(x.pos i : ℝ)| ≤ r := by
    rw [abs_le]
    have := abs_le.mp hv
    constructor <;> linarith
  exact_mod_cast ht

include hf hr in
theorem full_reg (A : D.Dynamics P ε) (n : ℕ) (hx : EndPoint.Level X) :
    largeReg (2*P.κ) (restrictSmooth A.S.rg.σ A.S.rg.hσ X (allShift A n m f)) ≤
      shiftCost D P.κ (bandMass P m M) r := by
  rw [largeReg_restrictSmooth,← Real.exp_sum,shiftCost,Real.exp_le_exp]
  let t := (mi 6).filter fun a => a ≠ 0
  let b := fun x => 2*P.κ * ∑ a ∈ t, qI x (pa a) (allShift A n m f)
  have hp := P.κp
  have hb (x) (_ : x ∈ blocks r) : b x ≤ 2*P.κ * ((mi 6).card * (D.massD [] * bandMass P m M)^2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum (fun a ha => full_qI hf A n m x a (mem_filter.mp ha).1)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (sq_nonneg _)
  change ∑ x ∈ X, b x ≤ _
  rw [← sum_filter_of_ne (p := fun x => x ∈ blocks r) (fun x h hx' =>
    by_contra fun hn => hx' (by have hz := fun a => full_off hf A n m (hx x h) hn a hr; simp [b,hz]))]
  refine (sum_le_sum_of_subset_of_nonneg (show X.filter (· ∈ blocks r) ⊆ blocks r from
    fun _ h => (mem_filter.mp h).2) (fun x _ _ => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => qI_nonneg _ _ _))).trans ?_
  exact (sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul])


include hf in
lemma full_directions (A : D.Dynamics P ε) (n m : ℕ) (X : Finset Blk) :
    directionNorm A.S.rg.σ A.S.rg.hσ X
      (restrictSmooth A.S.rg.σ A.S.rg.hσ X (allShift A n m f)) ≤
      jetRadius D (bandMass P m M) := by
  have hp := (jetRadius_pos D (bandMass_nn P m hf.2.1)).le
  apply directionNorm_restrict_le _ hp
  intro y _
  refine C2_le _ hp fun α hα z _ => ?_
  exact (full_bound hf A n m α (mem_mi.mpr (by omega)) z).trans (le_add_of_nonneg_left zero_le_one)

variable (hu : AtMark A 0 Y u) (h₁ : Volume.large A 0 0 P.κ u ≠ ⊤)
  (h₂ : Volume.star A 0 0 u ≠ ⊤)

include hf hr hu h₁ h₂ in
lemma full_local (n : ℕ) (hX : IsPoly P.L 0 X) :
    zeroFieldNorm A.S.rg.t (translate A (allShift A n m f) u X) ≤
      ENNReal.ofReal (jetPrice D P (bandMass P m M)) * (zeroFieldNorm A.S.rg.t (u X) +
        ENNReal.ofReal (P.starCost * ε^(9/4:ℝ) * shiftCost D P.κ (bandMass P m M) r) *
          fieldNorm A.S.rg.h P.κ (u X)) := by
  let v := restrictSmooth A.S.rg.σ A.S.rg.hσ X (allShift A n m f)
  let a := zeroFieldNorm A.S.rg.t (u X)
  let b := fieldNorm A.S.rg.h P.κ (u X)
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top h₂
    (le_polymerNorm P.odd.pos le_rfl hX (fun X => zeroFieldNorm A.S.rg.t (u X)))
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top h₁
    (le_polymerNorm P.odd.pos le_rfl hX (fun X => fieldNorm A.S.rg.h P.κ (u X)))
  have hv : largeReg P.κ v ≤ shiftCost D P.κ (bandMass P m M) r := by
    refine le_trans ?_ (full_reg hf hr A n hX.2)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [P.κp] : P.κ ≤ 2*P.κ)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity))
  obtain ⟨J,hJ⟩ := hu.2.2 X
  have hz : zeroFieldNorm A.S.rg.t (translate A (allShift A n m f) u X) = fieldJet A.S.rg.t J v := by
    have heq : translate A (allShift A n m f) u X = (J.shift v).toFun := by
      funext ψ
      rw [translate,← hJ,add_comm]
      rfl
    rw [heq,zeroFieldNorm,fieldJet_shift,add_zero]
  have h₀ : zeroFieldNorm A.S.rg.t J ≤ ENNReal.ofReal a.toReal := by
    rw [hJ,ENNReal.ofReal_toReal ha]
  have hh : fieldNorm A.S.rg.h P.κ J ≤ ENNReal.ofReal b.toReal := by
    rw [hJ,ENNReal.ofReal_toReal hb]
  have hR := jetRadius_pos D (bandMass_nn P m hf.2.1)
  have hL := zero_lt_one.trans P.L1
  have hq := Real.exp_pos (P.κ * gradientEnergy v)
  have hp : 0 < largeReg P.κ v := hq
  have hs : 0 < shiftCost D P.κ (bandMass P m M) r := hp.trans_le hv
  have ht := A.ref_one
  have hc := (show 0 ≤ P.starCost * ε^(9/4:ℝ) from
    (pow_nonneg (div_nonneg (zero_le_one.trans ht) A.radius_pos.le) _).trans A.S.ratio)
  rw [hz]
  refine (translated_jet J ht A.radius_pos P.κp.le hR (full_directions hf A n m X)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg h₀ hh).trans ?_
  have hprice : translationPrice A.S.rg.t (jetRadius D (bandMass P m M)) ≤ jetPrice D P (bandMass P m M) := by
    have := ref_le A
    unfold jetPrice translationPrice
    gcongr
  have hcost : (A.S.rg.t/A.S.rg.h)^9 * (b.toReal*largeReg P.κ v) ≤
      P.starCost * ε^(9/4:ℝ) * shiftCost D P.κ (bandMass P m M) r * b.toReal := by
    rw [mul_assoc (P.starCost * _),mul_comm (shiftCost _ _ _ _)]
    exact mul_le_mul A.S.ratio (mul_le_mul_of_nonneg_left hv ENNReal.toReal_nonneg)
      (by positivity) hc
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul hprice (add_le_add le_rfl hcost)
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (pow_nonneg
      (div_nonneg (zero_le_one.trans ht) A.radius_pos.le) _) (by positivity))) (jetPrice_pos P D (bandMass_nn P m hf.2.1)).le)).trans_eq ?_
  rw [ENNReal.ofReal_mul (jetPrice_pos P D (bandMass_nn P m hf.2.1)).le,
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_mul (mul_nonneg hc hs.le),ENNReal.ofReal_toReal hb]


include hf hr hu h₁ h₂ in
theorem full_star (n : ℕ) (p : ℝ) :
    Volume.star A 0 p (translate A (allShift A n m f) u) ≤
      ENNReal.ofReal (jetPrice D P (bandMass P m M)) * (Volume.star A 0 p u +
        ENNReal.ofReal (P.starCost * ε^(9/4:ℝ) * shiftCost D P.κ (bandMass P m M) r) *
          Volume.large A 0 p P.κ u) := by
  let a := ENNReal.ofReal (jetPrice D P (bandMass P m M))
  let b := ENNReal.ofReal (P.starCost * ε^(9/4:ℝ) * shiftCost D P.κ (bandMass P m M) r)
  let F := fun X => fieldNorm A.S.rg.h P.κ (u X)
  let Z := fun X => zeroFieldNorm A.S.rg.t (u X)
  change _ ≤ a * (polymerNorm P.L 0 p Z + b * polymerNorm P.L 0 p F)
  rw [← polymerNorm_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (polymerNorm_add_le _ _ _ _ _) zero_le)
  rw [← polymerNorm_mul]
  exact polymerNorm_mono_poly fun _ hX => full_local hf hr hu h₁ h₂ n hX

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
