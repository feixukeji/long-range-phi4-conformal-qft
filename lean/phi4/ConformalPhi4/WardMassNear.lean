import ConformalPhi4.WardMassAverage

/-! Uniform approximation on each bounded observation region. -/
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

open Initial MobileSource BoxStep FluctuationLaw Joint Polymer Ins BMS.Spatial
variable {F} (G : Context F U) {T R M : ℝ} {r k : ℕ} {f : Initial.Test} {x : R3}
    (hX : IsPoly P.L 0 X) (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
    (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
    (hx : Δ₀ ∈ X) (hB : X.card ≤ k)
    (hj : Located X (f ∘ euclid)) (hm : mass (f ∘ euclid) ≤ T)

include F hX hx in
lemma strip_cell (n : ℕ) :
    Stripped A X (contact A g m n X (F.cellVector n .square).val.val)
      (baseContact A g m n X (F.cellVector n .square).val) (fillPrice P X * readPrice P .square) := by
  apply strip_contact (F := F) hX hx _ _ (F.cell_bound n .square)
  intro Y hy
  rw [F.cell_eq,cellData_off _ _ _ _ _ hy]

include G hx hX hf hj hm in
theorem Context.cell_integral_error (n : ℕ) :
    ‖tiltedIntegral A (f ∘ euclid) X (translate A (offset A n f)
      (baseContact A g m n X (F.cellVector n .square).val)) - (cellPrediction A f n : ℂ)‖ ≤
      densityPrice D U T M X.card * ε := by
  let l := Source.factor A.J.M.P (smearSource (f ∘ euclid)) 1
  have hl : Measurable l := (factor_noise A.J.M hj.1 hm).meas
  have hL := Complex.measurable_ofReal.comp hl
  have h₁ : Measurable (fun ζ =>
      baseContact A g m n X (F.cellVector n .square).val X (shifted A X n f ζ)) := by
    have h := strip_cell (F := F) hX hx n
    have h' := h.full.sub h.error
    rw [sub_sub_cancel] at h'
    obtain ⟨u,hu⟩ := h'.mark.2.2 X
    simp only [← hu]
    exact u.shift_measurable _
  have h₂ := hL.mul (Complex.measurable_ofReal.comp (squareMean_meas A n f))
  obtain ⟨hi,hb⟩ := G.density_moment hj hm hX
  have he := A.S.small.range.1
  have hc := fieldPrice_nn P X.card
  have hq := momentPrice_pos D U M
  rw [← G.predicted_mean hX hf hx hj hm n]
  refine (integral_compare (d := 10*momentPrice D U M)
    (a := fieldPrice P X.card * ε * momentPrice D U M) (hL.mul h₁) h₂ hi ?_ ?_).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by unfold densityPrice; ring))
  · intro ζ
    have hh := G.eighth hX M ζ
    have hs := (poly_radius hf A n X ζ).1
    simp only [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((squareMean_bound hf hx A n ζ).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hs (by decide : 4 ≤ (8:ℕ))).trans hh)
        (by norm_num))) (abs_nonneg _)).trans_eq ?_
    unfold l; ring
  intro ζ
  simp only [Pi.mul_apply,Function.comp_apply,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((cell_interaction (F := F) hX hf hx n ζ).trans
    (mul_le_mul_of_nonneg_left (G.eighth hX M ζ) (by positivity))) (abs_nonneg _)).trans_eq ?_
  unfold l; ring

def cellValue (F : Dynamics.Frame A g m C B) (X : Finset Blk) (n : ℕ) (f : Initial.Test) :=
  finalValue A g m n 1 (f ∘ euclid)
    (translate A (offset A n f) (contact A g m n X (F.cellVector n .square).val.val))

include G hX hf hr hS hx hB hj hm in
theorem Context.cell_prediction (n : ℕ) :
    |F.cellValue X n f - cellPrediction A f n * (uncoveredRatio A g m n X).re| ≤
      uniformPrice D U T M r k * ε^(1/2:ℝ) := by
  let e := baseContact A g m n X (F.cellVector n .square).val
  let t := tiltedIntegral A (f ∘ euclid) X (translate A (offset A n f) e)
  let s := uncoveredRatio A g m n X
  let z := cellPrediction A f n
  have h := (strip_cell (F := F) hX hx n).mono (bareCap_le (some .square) P hB)
  have hp := G.compare_region hj hm hf hr hS n h.full
    (mul_nonneg (attachRate_pos P).le h.full.nn) h.error h.off
  have hi := G.cell_integral_error hX hf hx hj hm n
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have he : ε ≤ ε^(1/2:ℝ) := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num))
  have hf' := fieldPrice_nn P k
  have ht := momentPrice_pos D U M
  have hc := factorCost_pos N.K₁ T
  rw [uniformPrice,add_mul]
  refine (abs_sub_le _ (t*s).re _).trans (add_le_add hp ?_)
  change |(t*s).re - z*s.re| ≤ _
  rw [← Complex.re_ofReal_mul,← Complex.sub_re,← sub_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,mul_right_comm (densityPrice D U T M k)]
  have hnn : 0 ≤ densityPrice D U T M k := by unfold densityPrice; positivity
  exact mul_le_mul (hi.trans (mul_le_mul (density_mono D U M T hB) he hε.le hnn))
    (G.uncovered_bound hX hB n) (norm_nonneg _) (by positivity)

lemma prediction_cell_bound (A : D.Dynamics P ε) (hf : BoundedTest R M f) (n : ℕ) :
    |cellPrediction A f n| ≤ 10 * (max 1 (max (D.supD []) (amplitudeBound D P M)))^4 := by
  rw [cellPrediction,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := 10 * (max 1 (max (D.supD []) (amplitudeBound D P M)))^4)
    (by simp [cb_vol]) (fun z _ => ?_)).trans_eq (by simp [Measure.real,cb_vol])
  rw [Real.norm_eq_abs]
  exact scalar_bound (some .square) (le_max_left _ _) ((missing_bound A).trans
    ((le_max_left _ _).trans (le_max_right _ _))) ((probe_small A hf n _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

include G hX hf hr hS hx hB hj hm in
lemma Context.cell_quotient (n : ℕ) {d : ℝ} (hd : 0 < d)
    (hfloor : 1 ≤ d * |F.probeValue X n f none|) :
    |F.cellValue X n f / F.probeValue X n f none - cellPrediction A f n| ≤
      quotientPrice D U T M r k d * ε^(1/2:ℝ) := by
  have h₁ := G.cell_prediction hX hf hr hS hx hB hj hm n
  have h₂ := G.region_prediction hX hf hr hS hx none hB hj hm n
  rw [prediction,probeScalar,one_mul] at h₂
  unfold quotientPrice
  rw [mul_assoc _ (uniformPrice ..)]
  exact quotient_error hd hfloor (prediction_cell_bound A hf.bounded n) h₁ h₂

include G hS in
lemma Context.cell_vacuum (n : ℕ) :
    |finalValue A g m n 1 0 (F.cellVector n .square).val.val - cellPrediction A 0 n| ≤
      vacuumPrice D U * ε^(1/2:ℝ) := by
  have h₀ : F.probeValue {Δ₀} n 0 none = 1 := by
    rw [probeValue,no_translate,fullProbe]
    exact G.links.normalized n 1
  have h₁ : F.cellValue {Δ₀} n 0 = finalValue A g m n 1 0 (F.cellVector n .square).val.val := by
    rw [cellValue,no_translate]
    exact G.center_collect n _
  have h := G.cell_quotient (X := {Δ₀}) (single_poly _ rfl) no_test
    (r := 2) (by norm_num) hS (mem_singleton_self _) (k := 1) (by simp)
    (Initial.located_zero _) (T := 0) (show mass 0 ≤ 0 by simp [mass]) n one_pos (by rw [h₀]; norm_num)
  rwa [h₀,h₁,div_one] at h

def cellSquare (A : D.Dynamics P ε) (f : Initial.Test) (n : ℕ) (x : R3) :=
  ∫ z in cb Δ₀, probeMean A f n (euclid z + x)^2

lemma cell_subtract (A : D.Dynamics P ε) (h : HasCompactSupport f) (n : ℕ) (x : R3) :
    cellSquare A f n x = cellPrediction A (recenter f h x) n - cellPrediction A 0 n := by
  have hi (p : Initial.Test) : IntegrableOn (fun z => wick2 (missing A)
      (probeMean A p n (euclid z))) (cb Δ₀) := by
    apply ct_cb
    exact ((probe_cont A p n).comp euclid.continuous).pow 2 |>.sub continuous_const
  rw [cellPrediction,cellPrediction,← integral_sub (hi _) (hi _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have he : probeMean A (recenter f h x) n (euclid z) = probeMean A f n (euclid z+x) := by
    unfold probeMean
    rw [← integral_add_right_eq_self (fun y => D.P (scalingDimension ε) (P.L:ℝ)⁻¹
      ((P.L:ℝ)^n) (euclid z+x-y) * f y) x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [recenter_apply,show euclid z+x-(y+x) = euclid z-y by abel]
  have hz : probeMean A 0 n (euclid z) = 0 := by simp [probeMean]
  simp only [he,hz,wick2]; ring

variable (floor : MobileFloor A g m) (h : BoundedTest R M f)

include G hr hS hm floor h in
theorem Context.cell_near (n : ℕ) (x : R3) (hx : Δ₀ ∈ boxAt (-x) r) :
    |reading A g m n 1 r (-x) (recenter f h.compact x) (F.cellVector n .square) -
      cellSquare A f n x| ≤ nearPrice D U R M T r * ε^(1/2:ℝ) := by
  let f' := recenter f h.compact x
  let Y := boxAt (-x) r
  have hf' := recenter_test h x
  have hj := (hf'.encloses hr).located hf'.bounded.compact
  have hm' := (recenter_mass f h.compact x).trans_le hm
  have ht := G.cell_quotient (boxAt_poly P.odd.pos _ _) hf' hr hS hx
    (boxAt_card _ _) hj hm' n (d := floorPrice D R M) (Real.exp_pos _) (floor h hr n 1 x)
  have hv := G.cell_vacuum hS n
  obtain ⟨w,he,hw,_⟩ := G.seed_cap hf' hr n
  have hz := G.links.early.touch n 1 Y _ hj w hw Δ₀ hx Δ₀ rfl
    (tch_refl P.odd.pos _) (F.cellVector n .square).val
  rw [he] at hz
  have h₀ : mobilePair A g m n 1 (f' ∘ euclid) (mobileSeed A g m n r (-x) f')
      (F.cellVector n .square).val.val = 0 := by
    unfold mobilePair
    exact congrArg Complex.re hz
  rw [reading,h₀,zero_add,cell_subtract A h.compact,nearPrice,add_mul]
  rw [show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) by intros; ring]
  exact (abs_sub _ _).trans (add_le_add ht hv)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
