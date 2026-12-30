import ConformalPhi4.UV.Order
import ConformalPhi4.WardWeightedActivity

/-! 附录 A，B6：平移活动度的参数积分及其零场喷射。 -/

namespace ConformalPhi4.BMS.Order

open Flow Flow.FC Tiling MeasureTheory
open scoped ENNReal

section Integral

variable {n σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

/-- 从喷射的一个非负求和项取出该阶方向范数。 -/
private theorem sharp_from_jet {f : V → ℂ} {x : V} {h a : ℝ} {j : ℕ}
    (hh : 0 < h) (hj : j ≤ n) (hf : fieldJet n h f x ≤ ENNReal.ofReal a) :
    sharp q (iteratedFDeriv ℝ j f x) ≤ ENNReal.ofReal ((h ^ j / j.factorial)⁻¹ * a) := by
  have hw : 0 < h ^ j / (j.factorial : ℝ) := by positivity
  have ht := (Finset.single_le_sum
    (f := fun k => ENNReal.ofReal (h ^ k / k.factorial) * sharp q (iteratedFDeriv ℝ k f x))
    (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans hf
  rw [ENNReal.ofReal_mul (inv_pos.mpr hw).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht zero_le)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hw).le, inv_mul_cancel₀ hw.ne',
    ENNReal.ofReal_one, one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Field σ hσ X → ℂ}

private theorem integrable_value (H : DominatedJets μ F n) (x : V) :
    Integrable (fun ω => F ω x) μ := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ℂ Fin.elim0
  have hm := ev.continuous.comp_aestronglyMeasurable (H.meas 0 (Nat.zero_le n) x)
  change AEStronglyMeasurable (fun ω => iteratedFDeriv ℝ 0 (F ω) x Fin.elim0) μ at hm
  simp only [iteratedFDeriv_zero_apply] at hm
  obtain ⟨s, hs, b, hb, h⟩ := H.bound 0 (Nat.zero_le n) x
  exact hb.mono' hm (ae_of_all _ fun ω => by
    simpa only [norm_iteratedFDeriv_zero] using h ω x (mem_of_mem_nhds hs))

/-- 每一阶先交换导数与积分，再对单位方向取上确界。 -/
private theorem integral_jet_bound (H : DominatedJets μ F n) {r : ℝ} (hr : 0 < r)
    {b : Ω → ℝ} (hb : Integrable b μ) (hb₀ : ∀ ω, 0 ≤ b ω)
    (hjet : ∀ ω, fieldJet n r (F ω) 0 ≤ ENNReal.ofReal (b ω)) :
    zeroFieldNorm n r (fun φ => ∫ ω, F ω φ ∂μ) ≤
      ENNReal.ofReal (((n : ℝ) + 1) * ∫ ω, b ω ∂μ) := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (n + 1), ENNReal.ofReal (∫ ω, b ω ∂μ) := by
      unfold zeroFieldNorm fieldJet
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hw : 0 < r ^ j / (j.factorial : ℝ) := by positivity
      have he := sharp_integral_le (p := q) (H.integrable hj' 0)
        (hb.const_mul (r ^ j / (j.factorial : ℝ))⁻¹)
        (fun ω => mul_nonneg (inv_pos.mpr hw).le (hb₀ ω))
        (fun ω => sharp_from_jet hr hj' (hjet ω))
      rw [integral_const_mul] at he
      rw [H.interchange hj']
      refine (mul_le_mul_of_nonneg_left he zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul hw.le, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]

end Integral

noncomputable section Translation

variable {n σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {P : Measure Sm} {h κ : ℝ}
local notation "V" => Field σ hσ X
local notation "R" => restrictSmooth σ hσ X
local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

/-- 先把平移参数映入可分的场空间，再复合连续的高阶 Fréchet 导数。 -/
private theorem translate_meas (K : Activity n σ hσ X) (j : ℕ) (hj : j ≤ n) (φ : V) :
    AEStronglyMeasurable (fun ζ => iteratedFDeriv ℝ j (fun ψ => K (R ζ + ψ)) φ) P := by
  let (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  simp only [iteratedFDeriv_comp_add_left]
  exact ((contDiff_nat_iff_continuous_differentiable.mp K.smooth).1 j hj).comp_aestronglyMeasurable
    ((restrictSmooth_measurable σ hσ X).add measurable_const).aestronglyMeasurable

private theorem translate_bound (K : Activity n σ hσ X) (hk : 0 ≤ κ)
    (hf : fieldNorm n h κ K ≠ ⊤) (ζ : Sm) {φ : V} {D : ℝ} (hφ : largeReg (2 * κ) φ ≤ D) :
    fieldJet n h K (R ζ + φ) ≤ ENNReal.ofReal
      ((fieldNorm n h κ K).toReal * (largeReg (2 * κ) (R ζ) * D)) := by
  have hg : ENNReal.ofReal (largeReg κ (R ζ + φ)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have he : fieldJet n h K (R ζ + φ) ≤ fieldNorm n h κ K * ENNReal.ofReal (largeReg κ (R ζ + φ)) :=
    (ENNReal.div_le_iff hg ENNReal.ofReal_ne_top).mp
      (le_iSup (fun ψ => fieldJet n h K ψ / ENNReal.ofReal (largeReg κ ψ)) (R ζ + φ))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]
  exact he.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    ((largeReg_add_le hk (R ζ) φ).trans (mul_le_mul_of_nonneg_left hφ (Real.exp_pos _).le))) zero_le)

/-- 在每个背景的邻域内，所有阶的算子范数都由同一个可积调节子的常数倍控制。 -/
private theorem translate_dominated (K : Activity n σ hσ X) (B : TraceBound σ hσ X)
    (hh : 0 < h) (hk : 0 ≤ κ) (hf : fieldNorm n h κ K ≠ ⊤)
    (hi : Integrable (fun ζ => largeReg (2 * κ) (R ζ)) P) :
    DominatedJets P (fun ζ φ => K (R ζ + φ)) n := by
  obtain ⟨C, hC, hq⟩ := B
  refine ⟨fun ζ => K.smooth.comp (contDiff_const.add contDiff_id), translate_meas K, ?_⟩
  intro j hj x
  obtain ⟨D, hD, hs⟩ := largeReg_locally_bounded (mul_nonneg zero_le_two hk) x
  let M := (fieldNorm n h κ K).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hdom := ((hi.mul_const D).const_mul M).const_mul (h ^ j / (j.factorial : ℝ))⁻¹
  refine ⟨_, hs, _, hdom.const_mul ((C + 1) ^ j), fun ζ y hy => ?_⟩
  rw [iteratedFDeriv_comp_add_left]
  refine opNorm_of_sharp (by positivity : 0 < C + 1)
    (fun v => (hq v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    ?_ (sharp_from_jet hh hj (translate_bound K hk hf ζ (φ := y) hy))
  unfold largeReg
  positivity

end Translation

/-- B6 的参数积分步骤。全场范数给出局部支配，零场估计用半径 `r` 的逐点界。 -/
theorem average_jet {n σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {P : Measure Sm}
    [IsProbabilityMeasure P] (K : Activity n σ hσ X) (B : TraceBound σ hσ X)
    (h r κ : ℝ) (hh : 0 < h) (hr : 0 < r) (hk : 0 < κ) (hf : fieldNorm n h κ K ≠ ⊤)
    (hi : Integrable (fun ζ => largeReg (2 * κ) (restrictSmooth σ hσ X ζ)) P)
    (b : Sm → ℝ) (hb : Integrable b P)
    (hjet : ∀ ζ, fieldJet n r K (restrictSmooth σ hσ X ζ) ≤ ENNReal.ofReal (b ζ))
    (hb₀ : ∀ ζ, 0 ≤ b ζ) :
    (∀ φ, Integrable (fun ζ => K (restrictSmooth σ hσ X ζ + φ)) P) ∧
    ContDiff ℝ n (fun φ => ∫ ζ, K (restrictSmooth σ hσ X ζ + φ) ∂P) ∧
    zeroFieldNorm n r (fun φ => ∫ ζ, K (restrictSmooth σ hσ X ζ + φ) ∂P) ≤
      ENNReal.ofReal (((n : ℝ) + 1) * ∫ ζ, b ζ ∂P) := by
  have H := translate_dominated K B hh hk.le hf hi
  refine ⟨integrable_value H, H.contDiff, integral_jet_bound H hr hb hb₀ ?_⟩
  intro ζ
  simpa only [fieldJet, iteratedFDeriv_comp_add_left, add_zero] using hjet ζ

end ConformalPhi4.BMS.Order
