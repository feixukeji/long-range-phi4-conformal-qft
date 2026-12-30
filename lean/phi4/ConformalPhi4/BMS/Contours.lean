import ConformalPhi4.BMS.ContoursPath

/-! 附录 A 的四个插值轮廓。固定 L 后共用一个半径因子，
使涨落步在权重 4 下的输出满足权重 0 的抽取假设。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
attribute [local irreducible] QEstimate.count Readout.count Stability.rcount

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η : ℝ}
    {C B b K J r R : ℝ} {star : Bool} {z : ℂ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}

structure DiskBounds (n L : ℕ) (K₁ K₀ A κ Cₗ K J C b R r : ℝ) : Prop where
  pos : 0 < r
  radius : 3 + 54 * Extract.fee n L 0 ≤ R
  input : inputFee n L K₁ K₀ A K J * powers r ≤ b
  average : Cₗ * (inputFee n L K₁ K₀ A K J * powers r) ≤ 1/54
  vac : vacuumCost L K₁ (Readout.allowance K₁ K₀ A) * powers r ≤ Real.log 2
  margin : R * powers r ≤ Stability.margin n L K₁ (Readout.allowance K₁ K₀ A) C κ

lemma choose_powers {a : ℝ} (ha : 0 < a) : ∃ r > 0, powers r ≤ a := by
  let r := min 1 (a/3)
  have hr : 0 < r := by unfold r; positivity
  have h : r ≤ 1 := min_le_left ..
  refine ⟨r,hr,?_⟩
  have h₂ : r^2 ≤ r := by simpa using pow_le_pow_of_le_one hr.le h (by decide : 1 ≤ 2)
  have h₃ : r^3 ≤ r := by simpa using pow_le_pow_of_le_one hr.le h (by decide : 1 ≤ 3)
  unfold powers
  linarith [show r ≤ a/3 from min_le_right ..]

lemma choose_disks (n : ℕ) (hl : 0 < L) (h₁ : 0 < K₁) (h₀ : 0 < K₀) (ha : 0 < A)
    (hk : 0 < κ) (hc : 0 < Cₗ) (hC : 0 < C) (hb : 0 < b) (T : Costs σ L κ κ' K J) :
    ∃ R r, DiskBounds n L K₁ K₀ A κ Cₗ K J C b R r := by
  let I := inputFee n L K₁ K₀ A K J
  let F := Readout.allowance K₁ K₀ A
  let R := 3 + 54 * Extract.fee n L 0
  have hI : 0 < I := fee_pos ha h₀ T hl n K₁
  have hF : 0 < F := Readout.allowance_pos h₁ h₀ ha
  have hV := vacuumCost_pos L h₁ hF
  have hM := Stability.margin_pos h₁ hF hC.le hk n L
  have hR : 0 < R := by have := Extract.fee_pos n L 0; unfold R; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨r,hr,h⟩ := choose_powers (a :=
    min (min (b/I) ((1/54)/(Cₗ*I))) (min (Real.log 2 / vacuumCost L K₁ F)
      (Stability.margin n L K₁ F C κ/R))) (by positivity)
  simp only [le_min_iff] at h
  obtain ⟨⟨h₁',h₂⟩,h₃,h₄⟩ := h
  refine ⟨R,r,hr,le_rfl,(le_div_iff₀' hI).mp h₁',?_,(le_div_iff₀' hV).mp h₃,
    (le_div_iff₀' hR).mp h₄⟩
  rw [← mul_assoc]
  exact (le_div_iff₀' (mul_pos hc hI)).mp h₂

lemma DiskBounds.rpos (H : DiskBounds n L K₁ K₀ A κ Cₗ K J C b R r) : 0 < R := by
  have := Extract.fee_pos n L 0
  exact lt_of_lt_of_le (by positivity) H.radius

lemma extraction_cost (hR : 0 < R) (h : 3 + 54 * Extract.fee n L 0 ≤ R) :
    ENNReal.ofReal (1/54) + ENNReal.ofReal (Extract.fee n L 0 / R) ≤ ENNReal.ofReal 1 := by
  have hf := Extract.fee_pos n L 0
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h' : Extract.fee n L 0 / R ≤ 1/54 := (div_le_iff₀ hR).mpr (by linarith)
  linarith

theorem Setup.on_disk (H : Setup n σ L hσ K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η D M u)
    (ho : Odd L) (T : Costs σ L κ κ' K J) (hC : 0 < C) (hS : Stability.Sob σ hσ C)
    (avg : AverageBound n L B b) (hc : 0 < Cₗ) (hB : B ≤ Cₗ)
    (E : DiskBounds n L K₁ K₀ A κ Cₗ K J C b R r) (hz : Fits star d η z r) :
    polymerNorm L 1 0 (fun X => Extract.charge n (width star L ε c d) κ star X
      (path L ho ε D.cov M.P u z X)) ≤ ENNReal.ofReal 1 := by
  obtain ⟨U,P,hu,had⟩ := H.build T z
  obtain ⟨S,hs,hsp⟩ := H.average_activity ho had
  obtain ⟨F,hf⟩ := H.counter_activity z
  let w := width star L ε c d
  have hi := H.input_bound T hz
  rw [← hu.total] at hi
  have havg := avg H hB had ho star (hi.trans (ENNReal.ofReal_le_ofReal E.input))
  have ht : polymerNorm L 1 (0+4) (fun X => Extract.charge n w κ star X (S X)) ≤
      ENNReal.ofReal (1/54) := by
    simp only [zero_add,hs]
    refine havg.trans ((mul_le_mul_of_nonneg_left hi zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal E.average
  have hw : 1 ≤ Extract.unit L 0 := by
    rw [Extract.unit,Real.rpow_zero,one_mul]
    exact one_le_pow₀ H.L1
  have he := H.disk hf hC hS E.rpos E.vac E.margin hz
  rw [H.path_eq ho hu hs hf]
  exact (Extract.estimate (F₁ := F) (K := S) (star := star) H.hs ho.pos hw
    (H.widths star).1.hp H.hk.le E.radius hsp he ht).trans
    ((add_le_add_left ht _).trans (extraction_cost E.rpos E.radius))

theorem contours_uniform {n σ : ℕ} {K₁ A κ κ' : ℝ} (hn : 9 ≤ n) (hs : 4 ≤ σ)
    (h₁ : 0 < K₁) (ha : 0 < A) (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ)
    (hb : 10*κ ≤ GaussianSquare.budget K₁ σ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ cmin : ℝ, 0 < cmin → ∃ L₀ : ℕ, 180 ≤ L₀ ∧
    ∀ (L : ℕ) (ho : Odd L), L₀ ≤ L →
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, 0 < B ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ {ε d c δ η : ℝ} {hσ : 2 ≤ σ}, c ∈ Set.Icc cmin c₀ →
    ε ∈ Set.Ioc (0:ℝ) (1/5) → (L:ℝ)^ε ≤ 2 → d ∈ Set.Ioc (0:ℝ) d₀ →
    δ ∈ Set.Icc (0:ℝ) (1/6) → η ∈ Set.Icc (0:ℝ) (3/16) →
    ∀ (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D) (u : StepInput σ hσ),
    InStepRange n L A A κ c ε d δ η u → ∀ z : ℂ,
    let F := path L ho ε D.cov M.P
    let h := activityRadius c d
    let t := referenceRadius L ε
    (‖z‖ ≤ r * d^(-(1/4):ℝ) → globalFieldNorm n L 1 0 h κ (F (bareR u) z) ≤ ENNReal.ofReal B) ∧
    (‖z‖ ≤ r * d^(-(11/12):ℝ) → globalZeroNorm n L 1 0 t (F (bareR u) z) ≤ ENNReal.ofReal B) ∧
    (‖z‖ ≤ r * d^(-(3/16):ℝ) → globalFieldNorm n L 1 0 h κ (F u z) ≤ ENNReal.ofReal B) ∧
    (‖z‖ ≤ r * d^(-(11/16):ℝ) → globalZeroNorm n L 1 0 t (F u z) ≤ ENNReal.ofReal B) ∧
    (∀ Z, IsPoly L 1 Z → ContDiff ℝ n (F u z Z) ∧ ContDiff ℝ n (F (bareR u) z Z)) := by
  obtain ⟨c₀,hc₀,hsu⟩ := setup_uniform hn hs h₁ ha hk hk' hb
  obtain ⟨L₀,hl₀,hav⟩ := average_uniform n
  obtain ⟨C,hC,hS⟩ := Stability.sob_exists hs
  refine ⟨c₀,hc₀,fun cmin hmin => ⟨L₀,hl₀,?_⟩⟩
  intro L ho hl
  obtain ⟨B,b,hb',avg⟩ := hav L ho hl
  obtain ⟨K₀,h₀,Cₗ,hc,hB,Kᵥ,G,d₀,hd₀,box⟩ := hsu cmin hmin L ho (hl₀.trans hl) B
  obtain ⟨K,J,T⟩ := costs_exists hs ho.pos hk hk'
  obtain ⟨R,r,E⟩ := choose_disks n ho.pos h₁ h₀ ha hk hc hC hb' T
  refine ⟨r,E.pos,1,one_pos,d₀,hd₀,?_⟩
  intro ε d c δ η hσ hcc he hLe hd hδ hη D M u hu z F h t
  have H := box hcc he hLe hd hδ hη D M u hu
  refine ⟨fun hz => H.bare.on_disk ho T hC hS avg hc hB E (star := false) ?_,
    fun hz => H.bare.on_disk ho T hC hS avg hc hB E (star := true) ?_,
    fun hz => H.on_disk ho T hC hS avg hc hB E (star := false) ?_,
    fun hz => H.on_disk ho T hC hS avg hc hB E (star := true) ?_,
    fun Z hZ => ⟨(H.entire T ho hZ).smooth z,(H.bare.entire T ho hZ).smooth z⟩⟩
  · exact fit_disk H.hd E.pos (a := 1/4) le_rfl (by norm_num [degree]) hz
  · exact fit_disk H.hd E.pos (a := 11/12) le_rfl (by norm_num [degree]) hz
  · exact fit_disk H.hd E.pos (a := 3/16) (by norm_num [tilt])
      (by simp only [degree,Bool.false_eq_true,if_false]; linarith [hη.2]) hz
  · exact fit_disk H.hd E.pos (a := 11/16) (by norm_num [tilt])
      (by simp only [degree,if_true]; linarith [hη.2]) hz

end
end ConformalPhi4.BMS.Order.Interpolation
