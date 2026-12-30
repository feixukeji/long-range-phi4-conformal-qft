import ConformalPhi4.UV.Coupling.Remainder

/-! 九阶混合导数穿过两个涨落积分。底层聚合物可随层数和根移动。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {j : ℕ}

abbrev Space (X : Finset Blk) := BMS.Field 6 (show 2 ≤ 6 by decide) X
abbrev cut (X : Finset Blk) := restrictSmooth 6 (show 2 ≤ 6 by decide) X

def translated (O : Orbit P ε) (k : ℕ) (X : Finset Blk) (ζ : Sm) (φ : Space X) :=
  (O.x k).R X (cut X ζ + φ)

def average (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (X : Finset Blk) (φ : Space X) :=
  ∫ ζ, translated O k X ζ φ ∂J.M.P

lemma dominated (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (hx : IsPoly P.L 0 X) :
    DominatedJets J.M.P (translated O k X) 9 := by
  obtain ⟨K,hK⟩ := (O.adm k).regular X hx
  have hk := rem_bound O k hx
  rw [← hK] at hk
  have ha : 0 ≤ fluctuationStrength P.L ε P.κ' :=
    mul_nonneg P.κ'p.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hi : Integrable (fun ζ => |(1:ℝ)| * largeReg (2*P.κ) (cut X ζ)) J.M.P := by
    simp only [abs_one,one_mul]; exact (Bulk.estimate O J).largeReg_double P.κp.le hx.2 ha
  have hd := K.weightedShift_dom P.κp.le O.hpos (remCost_nn O) hk (r := fun _ => 1)
    measurable_const hi
  have he : translated O k X = fun ζ => (K.weightedShift (fun _ => 1) ζ).toFun := by
    funext ζ φ
    unfold translated
    rw [← hK]
    exact (one_smul ℝ _).symm
  rw [he]
  exact hd.dominated (Bulk.trace O hx.2)

private lemma integrable_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Sm} {F : Sm → E [×j]→L[ℝ] ℂ} (hi : Integrable F μ) (v : Fin j → E) :
    Integrable (fun ζ => F ζ v) μ := by
  let T := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℂ v
  refine (hi.norm.mul_const (∏ i, ‖v i‖)).mono'
    (T.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
  exact ae_of_all _ fun ζ => (F ζ).le_opNorm v

lemma interchange (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (hx : IsPoly P.L 0 X)
    (hj : j ≤ 9) (φ : Space X) (v : Fin j → Space X) :
    let F := fun ζ => iteratedFDeriv ℝ j ((O.x k).R X) (cut X ζ + φ) v
    Integrable F J.M.P ∧ iteratedFDeriv ℝ j (average O J k X) φ v = ∫ ζ, F ζ ∂J.M.P := by
  let T := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Space X) ℂ v
  have hd := dominated O J k hx
  have hi := hd.integrable hj φ
  intro F
  have he : F = fun ζ => T (iteratedFDeriv ℝ j (translated O k X ζ) φ) := by
    funext ζ
    unfold translated
    erw [iteratedFDeriv_comp_add_left]
    rfl
  rw [he]
  refine ⟨integrable_eval hi v,?_⟩
  change T (iteratedFDeriv ℝ j (fun y => ∫ ζ, translated O k X ζ y ∂J.M.P) φ) = _
  rw [hd.interchange hj]
  exact ContinuousMultilinearMap.integral_apply hi v

def difference (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (X : Finset Blk) :=
  average O (O.J k) k X - average O J k X

lemma integral_gap (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    {k : ℕ} (hk : k ≠ 0) (hx : IsPoly P.L 0 X) (hi : j ≤ 9)
    (φ : Space X) (v : Fin j → Space X) :
    iteratedFDeriv ℝ j (difference O J k X) φ v = ∫ ζ, jetGap O k φ v ζ ∂J.M.P := by
  have hs (I : O.S.rg.Shell) : ContDiff ℝ 9 (average O I k X) := (dominated O I k hx).contDiff
  obtain ⟨ia,ha⟩ := interchange O (O.J k) k hx hi φ v
  obtain ⟨ib,hb⟩ := interchange O J k hx hi φ v
  have hl : Measurable (linked O k) := smooth_meas _ _
  have he : J.M.P.map (linked O k) = (O.J k).M.P := hj.coupled hg hk
  rw [← he] at ia ha
  rw [difference,iteratedFDeriv_sub_apply ((hs _).of_le (by exact_mod_cast hi)).contDiffAt
    ((hs _).of_le (by exact_mod_cast hi)).contDiffAt,sub_apply,ha,hb,
    integral_map hl.aemeasurable ia.aestronglyMeasurable]
  erw [← integral_sub (ia.comp_measurable hl) ib]
  rfl

theorem mixed_bound (ht : O.Ten) (h : Higher O) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (n : ℕ) (hi : j ≤ 9) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ X, IsPoly P.L 0 X → X.card ≤ n →
      ∀ φ : Space X, ∀ v : Fin j → Space X,
      (∀ i, directionNorm 6 (show 2 ≤ 6 by decide) X (v i) ≤ O.S.rg.h) →
        ‖iteratedFDeriv ℝ j (difference O J k X) φ v‖ ≤ δ * largeReg (2*P.κ) φ := by
  filter_upwards [mixed_average ht h hj hg n hi hd,eventually_gt_atTop 0] with k hk hk' X hx hn φ v hv
  obtain ⟨b,hb,hle,hb'⟩ := hk X hx hn φ v hv
  rw [integral_gap hj hg hk'.ne' hx hi]
  exact (norm_integral_le_of_norm_le hb (ae_of_all _ hle)).trans hb'

end
end ConformalPhi4.Flow.FC.UV.Coupling
