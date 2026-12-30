import ConformalPhi4.UV.Marked.Roll

/-! 对内部胞腔的源作 Cameron–Martin 平移。积分区域与分母保持原样。
可在任意前缀停下，外部场 ψ 无须满足正则性条件。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open ProbabilityTheory BMS.FluctuationLaw
open scoped ContDiff
variable {s : SD} {v : VB s} {j i R : ℕ} {u : Sm}

def reflected (v : VB s) (i : ℕ) : Sm :=
  ⟨fun x => Aux.bands s.D s.L i (-x), by
    unfold Aux.bands
    refine ContDiff.sum (𝕜 := ℝ) (n := ∞) (s := Finset.range i)
      (f := fun k (x : E3) => layerValue s.D s.L k (-x)) fun k _ => ?_
    have hc : ContDiff ℝ ∞ (fun x : E3 => ((s.L:ℝ)^k)⁻¹ • (-x)) := by fun_prop
    exact (contDiff_const (c := (((s.L:ℝ)^k)^(-s.D.Δ))^2)).mul ((noiseGamma_contDiff s.D v.P s.odd s.large k).comp hc)⟩

def offset (v : VB s) (i : ℕ) (u : Sm) := cvl u (reflected v i)

lemma offset_eval (v : VB s) (i : ℕ) (hu : Cs u) (x : E3) :
    (offset v i u : E3 → ℝ) x = ∫ y, (u : E3 → ℝ) y * Aux.bands s.D s.L i (y-x) := by
  rw [offset,cvl_apply hu]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change _ * Aux.bands s.D s.L i (-(x-y)) = _
  rw [neg_sub]

lemma offset_cov (v : VB s) (hi : i ≤ j) (hu : Cs u)
    (hr : ∀ y : E3, (s.L:ℝ)^(j-1) < ‖y‖ → (u : E3 → ℝ) y = 0) (x : E3) :
    (∫ ζ, (ζ : E3 → ℝ) x * smearSource u ζ ∂roll v j i) =
      (offset v i u : E3 → ℝ) x := by
  have h := roll_inside v hi
  rw [offset_eval v i hu,h.1.moment (Ward1.BC.ofCont (sm_cont _) hu)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hy : ‖y‖ ≤ (s.L:ℝ)^(j-1)
  · rw [h.2 _ _ hy]
  rw [hr _ (lt_of_not_ge hy),zero_mul,zero_mul]

lemma ell_smear (f : E3 → ℝ) : ell f = smearSource f := by
  funext ζ
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm ..)

/-- 平移整个未倾斜的有限噪声律，允许被积函数依赖所有场点。 -/
theorem inside_cm (v : VB s) (hi : i ≤ j) (hu : Cs u)
    (hr : ∀ y : E3, (s.L:ℝ)^(j-1) < ‖y‖ → (u : E3 → ℝ) y = 0) :
    (roll v j i).tilted (ell u) = (roll v j i).map (fun ζ => ζ + offset v i u) ∧
      (∫ ζ, Real.exp (ell u ζ) ∂roll v j i) = Real.exp (ell u (offset v i u) / 2) := by
  have h := (roll_inside v hi).1
  have hb := Ward1.BC.ofCont (sm_cont _) hu
  have he := offset_cov v hi hu hr
  have hx := (Volume.exp_one (h.source hb).1 (h.source hb).2).2
  rw [h.variance hb _ he,← ell_smear] at hx
  exact ⟨by rw [ell_smear]; exact h.translate hb he,hx⟩

lemma cm_integral (v : VB s) (hi : i ≤ j) (hu : Cs u)
    (hr : ∀ y : E3, (s.L:ℝ)^(j-1) < ‖y‖ → (u : E3 → ℝ) y = 0)
    {F : Sm → ℝ} (hm : Measurable F) :
    (∫ ζ, Real.exp (ell u ζ) * F ζ ∂roll v j i) =
      Real.exp (ell u (offset v i u) / 2) * ∫ ζ, F (ζ+offset v i u) ∂roll v j i := by
  obtain ⟨ht,he⟩ := inside_cm v hi hu hr
  have hf : Measurable (fun ζ : Sm => ζ + offset v i u) := measurable_id.add_const _
  rw [← integral_map hf.aemeasurable hm.aestronglyMeasurable,← ht,integral_tilted,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [smul_eq_mul,he]
  field_simp

lemma prefix_cm (v : VB s) (hi : i ≤ j) (h : Tst u R)
    (hr : (R:ℝ) ≤ (s.L:ℝ)^(j-1)) (hc : Bxk R ⊆ act (boxes s.L j) 0) (ψ : Sm) :
    v.B.ZO (boxes s.L j) v.B.V (fun φ => Real.exp (ell u φ)) i ψ =
      Real.exp (ell u (offset v i u) / 2 + ell u ψ) *
        v.B.Zi (boxes s.L j) v.B.V i (offset v i u + ψ) := by
  have hu : Cs u := HasCompactSupport.intro (isCompact_closedBall 0 (R:ℝ)) fun y hy =>
    h.supp y (by rwa [mem_closedBall_zero_iff,not_le] at hy)
  have hs := cm_integral v hi hu (fun y hy => h.supp y (hr.trans_lt hy))
    (F := fun ζ => Real.exp (action v j (ζ+ψ)))
    (((action_meas v j).comp (measurable_id.add_const ψ)).exp)
  have he (ζ : Sm) : ell u (ζ+ψ) = ell u ψ + ell u ζ := by
    simpa only [one_smul,one_mul,add_comm] using h.line ζ ψ 1
  rw [exp_insertion h (sm_cont u) hc,partition,Real.exp_add,mul_comm _ (Real.exp (ell u ψ)),
    mul_assoc]
  simp only [add_assoc] at hs
  simp only [he,Real.exp_add,mul_assoc]
  rw [integral_const_mul,hs]

lemma prefix_gas (v : VB s) (hi : i ≤ j) (h : Tst u R)
    (hr : (R:ℝ) ≤ (s.L:ℝ)^(j-1)) (hc : Bxk R ⊆ act (boxes s.L j) 0) (ψ : Sm) :
    v.B.ZO (boxes s.L j) v.B.V (fun φ => Real.exp (ell u φ)) i ψ =
      Real.exp (ell u (offset v i u) / 2 + ell u ψ) *
        (Real.exp (-v.B.EΩ (boxes s.L j) i) *
          v.B.ZZ (boxes s.L j) v.B.V i (offset v i u + ψ)) := by
  rw [prefix_cm v hi h hr hc,Bulk.Zi_eq v.fl v.est v.sm.s156.κ_nonneg
    v.sm.s156.p_nonneg v.R2 (boxes_levels s.odd s.large j) v.B.nice_V (fun _ _ => rfl)]

end
end ConformalPhi4.Flow.FC.UV.Marked
