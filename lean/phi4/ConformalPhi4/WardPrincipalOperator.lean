import ConformalPhi4.WardPrincipalBound
import ConformalPhi4.WardOperators

/-! Principal coefficient on the two possible input spaces. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}

abbrev W (A : D.Dynamics P ε) (a : ℝ) (y : Blk) :=
  ↥(anchoredSpace A.S.rg.σ A.S.rg.hσ P.L A.S.rg.h A.S.rg.t a y)

variable {a K₀ CL G p : ℝ}

def rep (v : A.W a y) : Family A := fun X => ((Anchored.spec v).regular X).choose

lemma rep_val (v : A.W a y) : (fun X => (rep v X).toFun) = v.val :=
  funext fun X => ((Anchored.spec v).regular X).choose_spec

lemma rep_off (v : A.W a y) (X) (hx : y ∉ X) (φ) : rep v X φ = 0 :=
  (congrFun (congrFun (rep_val v) X) φ).trans ((Anchored.spec v).anchor X hx φ)

lemma rep_poly (v : A.W a y) : SupportedOnPolymers P.L 0 (fun X => rep v X) := by
  rw [rep_val]; exact (Anchored.spec v).support

lemma rep_norm (v : A.W a y) :
    globalFieldNorm P.L 0 0 A.S.rg.h a (fun X => rep v X) = ENNReal.ofReal (Anchored.size v) := by
  rw [rep_val,Anchored.size_eq]

lemma rep_jet (v : A.W a y) :
    globalZeroNorm P.L 0 0 A.S.rg.t (fun X => rep v X) = ENNReal.ofReal (Anchored.starNorm v) := by
  rw [rep_val,Anchored.star_eq]

lemma rep_fin (v : A.W a y) (X) : fieldNorm A.S.rg.h a (rep v X) ≠ ⊤ :=
  supported_finite P.odd.pos (rep_poly v) ((rep_norm v).trans_ne ENNReal.ofReal_ne_top) X

lemma field_mono {f : RemainderData A.S.rg.σ A.S.rg.hσ} (ha : P.κ ≤ a) :
    globalFieldNorm P.L 0 0 A.S.rg.h a f ≤ globalFieldNorm P.L 0 0 A.S.rg.h P.κ f := by
  refine polymerNorm_mono_poly fun X _ => iSup_mono fun x => ENNReal.div_le_div_left ?_ _
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha ?_))
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp

def mainFormula (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : A.W a y) :=
  principalMap P.odd ε A.J.D.cov A.J.M.P (A.input g m k).g (A.input g m k).m y (rep v)

def MainBound (A : D.Dynamics P ε) (g m a K : ℝ) : Prop :=
  ∀ (k : ℕ) (y : Blk) (v : A.W a y) (q : ℝ), q ≤ 10 →
    globalFieldNorm P.L 1 q A.S.rg.h P.κ (A.mainFormula g m k v) ≤
      ENNReal.ofReal ((4096:ℝ)^8) * ENNReal.ofReal (Anchored.size v) ∧
    globalZeroNorm P.L 1 q A.S.rg.t (A.mainFormula g m k v) ≤
      ENNReal.ofReal ((4096:ℝ)^8 * K) *
        ENNReal.ofReal (Anchored.starNorm v + P.starCost * ε^(9/4:ℝ) * Anchored.size v)

def OnShell (A : D.Dynamics P ε) (a K₀ CL G p : ℝ) :=
  LocalEstimates N.K₁ K₀ P.Kv CL P.A a P.κ' P.c (1/8) G
    6 P.L (by decide) ε (D.center P.L ε) p A.J.D A.J.M

variable (H : A.Critical g m) (he : P.A*ε ≤ 1)
  (E : A.OnShell a K₀ CL G p) (ha : P.κ ≤ a) (ha' : a ≤ 2*P.κ)
  (hl : (4096:ℝ)^9 ≤ P.L)

include H he E ha ha' hl in
theorem Critical.main_bound : A.MainBound g m a K₀ := by
  intro k y v q hq
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hk := P.κp.le.trans ha
  have hr : 2*a * (P.L:ℝ)^(1-2*scalingDimension ε) ≤ P.κ := by
    have h₁ : (P.L:ℝ)^(1-2*scalingDimension ε) ≤ (P.L:ℝ)^(-(2/5):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le P.L1.le
        (by unfold scalingDimension; linarith [A.S.small.range.2])
    have h₂ : (P.L:ℝ)^(1-2*scalingDimension ε) ≤ 1/4 := by linarith [P.reg]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hk,P.κp]
  obtain ⟨_,h₁,h₂⟩ := LocalEstimates.principal E hk A.alpha_nonneg A.radius_pos P.odd hl hd hr
    A.S.pos (H.couplings he k) y (rep v) ((rep_norm v).trans_ne ENNReal.ofReal_ne_top)
      ((rep_jet v).trans_ne ENNReal.ofReal_ne_top) hq
  have hh : 0 ≤ P.starCost * ε^(9/4:ℝ) := by
    have := P.cp
    have := N.hi_pos
    have := A.S.small.range.1
    unfold Plan.starCost; positivity
  rw [← rep_norm]
  refine ⟨h₁,h₂.trans ?_⟩
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (apply_nonneg Anchored.starNorm v)
    (mul_nonneg hh (apply_nonneg Anchored.size v)),ENNReal.ofReal_mul hh,← rep_norm,← rep_jet]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal A.S.ratio) zero_le)) zero_le

include H he E ha in
theorem Critical.line_at (k : ℕ) (v : A.W a y) :
    ∃ K : Family A, (fun X => (K X).toFun) = A.bulkInput g m k ∧
      Nonempty (StepLine A.J.M P.odd (A.input g m k) K (rep v) y) := by
  obtain ⟨K,hK⟩ := H.represents k
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  refine ⟨K,hK,LocalEstimates.stepLine E (P.κp.le.trans ha) A.alpha_nonneg P.odd hd
    A.S.pos A.radius_pos (H.couplings he k) ?_ (rep_poly v) ?_
    ((rep_norm v).trans_ne ENNReal.ofReal_ne_top) (rep_off v)⟩
  · rw [hK]; exact stepInputK_supported _ (H.adm k).support
  · rw [hK]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) ((field_mono (A := A) ha).trans (H.input_bounds he k).1)

lemma formula_relabel {K : Family A} {v : A.W a y}
    (T : StepLine A.J.M P.odd (A.input g m k) K (rep v) y) :
    relabelRemainder P.L 0 1 T.bare = relabelRemainder P.L 0 1 (A.mainFormula g m k v) := by
  funext X φ
  simp only [relabelRemainder]
  split_ifs with hx
  · exact congrFun (T.bare_eq_principal (rep_poly v) (rep_off v) (isPoly_blockAtLayer P.odd.pos hx)) _
  · rfl

structure Principal (A : D.Dynamics P ε) (g m a K : ℝ) (k : ℕ) (y : Blk) where
  map : A.W a y →ₗ[ℝ] A.V (parentMark P.L y)
  formula : ∀ v, (map v).val = relabelRemainder P.L 0 1 (A.mainFormula g m k v)
  main_h : ∀ v, Anchored.size (map v) ≤ 4096^8 * Anchored.size v
  main_star : ∀ v, Anchored.starNorm (map v) ≤ 4096^8 * K *
    (Anchored.starNorm v + P.starCost * ε^(9/4:ℝ) * Anchored.size v)

theorem Operators.main_eq (T : Operators A g m C B k y) (U : Principal A g m P.κ K₀ k y) :
    T.main = U.map := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨o,_,ho⟩ := T.realize v
  apply Subtype.ext
  rw [ho,o.main_eq,U.formula]
  exact formula_relabel (v := v) o.line

include H he E ha ha' hl in
theorem Critical.principal_operator (hK : 0 < K₀) (k : ℕ) (y : Blk) :
    Nonempty (Principal A g m a K₀ k y) := by
  have h₀ := H.main_bound he E ha ha' hl
  choose K _hrep hT using (H.line_at he E ha k (y := y))
  let T (v : A.W a y) := (hT v).some
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hk := P.κp.le.trans ha
  have hn (x z : ℝ) := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := x))
    (ENNReal.ofReal_ne_top (r := z))
  have hb (v : A.W a y) := Anchored.transfer (y := y) P.odd.pos (A.mainFormula g m k v)
    (fun Z hz => by
      erw [mainFormula,← (T v).bare_eq_principal (rep_poly v) (rep_off v) hz]
      exact (T v).bare_regular E hk A.alpha_nonneg A.radius_pos hd (rep_fin v) (rep_off v) Z hz)
    (fun Z hz h => by
      erw [mainFormula,← (T v).bare_eq_principal (rep_poly v) (rep_off v) hz]
      exact (T v).bare_off (rep_off v) Z hz h)
    (by norm_num : (0:ℝ) ≤ 10) (hn _ _) (hn _ _) (h₀ k y v 10 le_rfl).1 (h₀ k y v 10 le_rfl).2
  choose F hF hf ht using hb
  have hlin (u v : A.W a y) (b d : ℝ) : F (b • u + d • v) = b • F u + d • F v := by
    let w := b • u + d • v
    have hcomb (X) (φ) : rep w X φ = (b:ℂ)*rep u X φ + (d:ℂ)*rep v X φ := by
      rw [congrFun (rep_val w) X,congrFun (rep_val u) X,congrFun (rep_val v) X]
      simp only [w,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
        Complex.real_smul]
    have hrel (x : A.W a y) := (hF x).trans (formula_relabel (T x)).symm
    have hsum := (T w).bare_linear (T u) (T v) E hk A.alpha_nonneg A.radius_pos
      (rep_fin u) (rep_fin v) (rep_off w) (rep_off u) (rep_off v) hcomb
    apply Subtype.ext
    change (F w).val = b • (F u).val + d • (F v).val
    rw [hrel w,hrel u,hrel v]
    funext X φ
    simp only [relabelRemainder,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
    split_ifs with hx
    · exact hsum _ (isPoly_blockAtLayer P.odd.pos hx) _
    · simp
  refine ⟨⟨{ toFun := F,
              map_add' := fun u v => by simpa using hlin u v 1 1,
              map_smul' := fun b u => by simpa using hlin u u b 0 },
            hF,?_,?_⟩⟩
  · intro v
    have h := hf v
    rw [← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (apply_nonneg Anchored.size v))).mp h
  · intro v
    have h := ht v
    rw [← ENNReal.ofReal_mul (by positivity)] at h
    have hn₁ : 0 ≤ P.starCost * ε^(9/4:ℝ) := by
      have := P.cp
      have := N.hi_pos
      have := A.S.small.range.1
      unfold Plan.starCost; positivity
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (add_nonneg (apply_nonneg Anchored.starNorm v) (mul_nonneg hn₁
        (apply_nonneg Anchored.size v))))).mp h

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
