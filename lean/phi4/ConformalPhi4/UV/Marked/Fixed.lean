import ConformalPhi4.UV.Marked.Bare

/-! 固定放大层的实矩泛函。紧支集上只取零阶界，
大的实源仍然允许使用同一个零末场。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {R M : ℝ} {p q : Test}

def InBall (R : ℝ) (p : Test) := ∀ x, R < ‖x‖ → p x = 0

lemma InBall.compact (h : InBall R p) : HasCompactSupport p :=
  HasCompactSupport.intro (isCompact_closedBall 0 R)
    fun x hx => h x (by rwa [mem_closedBall_zero_iff,not_le] at hx)

lemma InBall.smul (h : InBall R p) (t : ℝ) : InBall R (t • p) :=
  fun x hx => by simp [h x hx]

lemma InBall.add (hp : InBall R p) (hq : InBall R q) : InBall R (p+q) :=
  fun x hx => by simp [hp x hx,hq x hx]

lemma inBall_of_compact (h : HasCompactSupport p) : ∃ R : ℝ, InBall R p := by
  obtain ⟨R,hR⟩ := h.isBounded.subset_closedBall 0
  exact ⟨R,fun x hx => image_eq_zero_of_notMem_tsupport fun hr =>
    not_lt.mpr (mem_closedBall_zero_iff.mp (hR hr)) hx⟩

lemma fixed_source (Δ : ℝ) {t : ℝ} (ht : 0 < t) {r : ℕ} (hr : R/t ≤ r)
    (hp : InBall R p) : Tst (fU Δ t p) r := by
  obtain ⟨_,h⟩ := fU_tst Δ ht hp.compact
  refine ⟨h.int,fun x hx => ?_⟩
  rw [fU,hp _ ?_,mul_zero]
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  exact ((div_lt_iff₀ ht).mp ((hr.trans_lt hx).trans_le (toLp_ge x))).trans_eq (mul_comm ..)

lemma fixed_bound (H : Ready W w e) (O : Orbit P e) (n : ℕ) (R M : ℝ) :
    ∃ C > (0:ℝ), ∀ p, InBall R p → (∀ x, |p x| ≤ M) →
      |bareLimit H O n p| ≤ C ∧
      ∀ᶠ j in atTop, |value H O n j p - bareLimit H O n p| ≤ C * (1/2)^j := by
  let t := ((P.L:ℝ)^n)⁻¹
  have ht : 0 < t := inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) _)
  obtain ⟨r,hr⟩ := exists_nat_ge (R/t)
  let M' := t^(3-scalingDimension e)*M
  let K := Metric.closedBall (0:E3) (r:ℝ)
  let T := volume.real K * M'
  let C := errorCost H O r M' T
  refine ⟨|C|+1,by positivity,fun f hf hm => ?_⟩
  have h := fixed_source (scalingDimension e) ht hr hf
  let g := fU (scalingDimension e) t f
  have hg (y) : |g y| ≤ M' := by
    unfold g fU
    rw [ abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht _)]
    exact mul_le_mul_of_nonneg_left (hm _) (Real.rpow_pos_of_pos ht _).le
  have hi : (∫ y, |g y|) ≤ T := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun y hy =>
      abs_eq_zero.mpr (h.supp y (by rwa [mem_closedBall_zero_iff,not_le] at hy)))]
    refine (integral_mono h.int.abs.integrableOn
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne) hg).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul]
  obtain ⟨hb,hj⟩ := bare_tail H O n hf.compact rfl h hg hi
  have hc : C ≤ |C|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨hb.trans hc,hj.mono fun _ he => he.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

theorem value_limit (H : Ready W w e) (O : Orbit P e) (n : ℕ) (hp : HasCompactSupport p) :
    Tendsto (fun j => value H O n j p) atTop (𝓝 (bareLimit H O n p)) := by
  obtain ⟨R,hR⟩ := inBall_of_compact hp
  obtain ⟨_,M,hM⟩ := boundedTest_of_compact hp
  obtain ⟨C,_,h⟩ := fixed_bound H O n R M
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (h p hR hM.sup).2
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul C)

lemma value_int (H : Ready W w e) (O : Orbit P e) (n : ℕ) (hp : HasCompactSupport p) :
    ∀ᶠ j in atTop, Integrable (fun x => Real.exp (observe P e n p x)) (law (H.volumeData O) j) := by
  simpa only [fits,one_mul] using exists_exp H O n hp 1

lemma value_eq_integral (H : Ready W w e) (O : Orbit P e) (n j : ℕ) (p : Test) :
    value H O n j p = ∫ x, Real.exp (observe P e n p x) ∂law (H.volumeData O) j := by
  simp only [value,lap,one_mul]

lemma observe_add (P : Plan N) (e : ℝ) (n : ℕ) (hp : HasCompactSupport p) (hq : HasCompactSupport q)
    (φ : Sm) : observe P e n (p+q) φ = observe P e n p φ + observe P e n q φ := by
  have ht := inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) n)
  obtain ⟨_,hf⟩ := fU_tst (scalingDimension e) ht hp
  obtain ⟨_,hg⟩ := fU_tst (scalingDimension e) ht hq
  unfold observe ell
  rw [← integral_add (hf.mul_int φ) (hg.mul_int φ)]
  exact integral_congr_ae (ae_of_all _ fun y => by simp [fU,mul_add])

lemma limit_convex (H : Ready W w e) (O : Orbit P e) (n : ℕ)
    (hp : HasCompactSupport p) (hq : HasCompactSupport q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    bareLimit H O n (a • p + b • q) ≤ a * bareLimit H O n p + b * bareLimit H O n q := by
  have h₁ : HasCompactSupport (a • p : Test) := HasCompactSupport.smul_left (f := fun _ => a) hp
  have h₂ : HasCompactSupport (b • q : Test) := HasCompactSupport.smul_left (f := fun _ => b) hq
  have h₃ : HasCompactSupport (a • p + b • q : Test) := h₁.add h₂
  refine le_of_tendsto_of_tendsto (value_limit H O n h₃)
    (((value_limit H O n hp).const_mul a).add ((value_limit H O n hq).const_mul b)) ?_
  filter_upwards [value_int H O n h₃,value_int H O n hp,value_int H O n hq] with j hu hv hw
  simp only [value_eq_integral]
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hv.const_mul a) (hw.const_mul b)]
  refine integral_mono hu ((hv.const_mul a).add (hw.const_mul b)) (fun φ => ?_)
  simp only [observe_add P e n h₁ h₂,observe_smul]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

end
end ConformalPhi4.Flow.FC.UV.Marked
