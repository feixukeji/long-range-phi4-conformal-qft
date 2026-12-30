import ConformalPhi4.UV.Marked.Shift
import ConformalPhi4.UV.Marked.Reduction

/-! §4 的平移公式用于实际检验。取完整深度时，分子、分母的
真空因子抵消，剩下有确定背景的混合铺砌配分函数之比。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {s : SD} {f : Test} {n : ℕ}

def source (L : ℕ) (d : ℝ) (n : ℕ) (f : Test) : Sm :=
  let t := ((L:ℝ)^n)⁻¹
  scl (t^(3-d)) t (raw f)

lemma source_eq (L : ℕ) (d : ℝ) (n : ℕ) (f : Test) :
    (source L d n f : E3 → ℝ) = fU d ((L:ℝ)^n)⁻¹ f := by
  funext x
  simp only [source,scl_apply,raw,fU,Function.comp_apply,map_smul]
  rfl

lemma source_compact (P : Plan N) (e : ℝ) (n : ℕ) (hf : HasCompactSupport f) :
    Cs (source P.L (scalingDimension e) n f) := by
  obtain ⟨R,hr⟩ := fU_tst (scalingDimension e) (inv_pos.mpr
    (pow_pos (zero_lt_one.trans P.L1) n)) hf
  unfold Cs; rw [source_eq]
  exact HasCompactSupport.intro (isCompact_closedBall 0 (R:ℝ))
    fun x hx => hr.supp x (by rwa [mem_closedBall_zero_iff,not_le] at hx)

lemma source_covered (s : SD) {u : Sm} (hu : Cs u) :
    ∃ R, Tst u R ∧ ∀ᶠ j : ℕ in atTop,
      (R:ℝ) ≤ (s.L:ℝ)^(j-1) ∧ Bxk R ⊆ act (boxes s.L j) 0 := by
  obtain ⟨b,hb⟩ := (Ward1.BC.ofCont (sm_cont _) hu).supp
  obtain ⟨R,hR⟩ := exists_nat_ge b
  have hL : 1 < (s.L:ℝ) := by exact_mod_cast (show 1 < s.L by have := s.large; omega)
  refine ⟨R,⟨(sm_cont u).integrable_of_hasCompactSupport hu,fun x hx =>
    hb x (hR.trans_lt hx)⟩,?_⟩
  exact ((tendsto_pow_atTop_atTop_of_one_lt hL).comp
    (tendsto_sub_atTop_nat 1)).eventually_ge_atTop _ |>.and (cover s R)

def insertionShift (H : Ready W w e) (O : Orbit P e) (n i : ℕ) (f : Test) :=
  offset (H.volumeData O) i (source P.L (scalingDimension e) n f)

def varianceAt (H : Ready W w e) (O : Orbit P e) (n i : ℕ) (f : Test) :=
  observe P e n f (insertionShift H O n i f)

def gasRatio (H : Ready W w e) (O : Orbit P e) (n j : ℕ) (f : Test) :=
  let v := H.volumeData O
  let Z := v.B.ZZ (boxes P.L j) v.B.V j
  Z (insertionShift H O n j f) / Z 0

theorem front (H : Ready W w e) (O : Orbit P e) (n : ℕ) (hf : HasCompactSupport f) :
    let v := H.volumeData O
    ∀ᶠ j in atTop, ∀ i ≤ j, ∀ ψ : Sm,
      v.B.ZO (boxes P.L j) v.B.V (fun φ => Real.exp (observe P e n f φ)) i ψ =
        Real.exp (varianceAt H O n i f / 2 + observe P e n f ψ) *
          (Real.exp (-v.B.EΩ (boxes P.L j) i) *
            v.B.ZZ (boxes P.L j) v.B.V i (insertionShift H O n i f + ψ)) := by
  intro v
  obtain ⟨_,hr,hj⟩ := source_covered (W.data O.S) (source_compact P e n hf)
  filter_upwards [hj] with j hj i hi ψ
  simp only [varianceAt,insertionShift,observe,← source_eq]
  exact prefix_gas v hi hr hj.1 hj.2 ψ

theorem terminal (H : Ready W w e) (O : Orbit P e) (n : ℕ) (hf : HasCompactSupport f) :
    ∀ᶠ j in atTop, value H O n j f =
      Real.exp (varianceAt H O n j f / 2) * gasRatio H O n j f := by
  let v := H.volumeData O
  filter_upwards [value_eq H O n hf,front H O n hf] with j hv hj
  have h₀ : observe P e n f 0 = 0 := by
    unfold observe ell
    exact integral_eq_zero_of_ae (ae_of_all _ fun _ => zero_mul _)
  have he := hj j le_rfl 0
  rw [h₀,add_zero,add_zero] at he
  have hz := Bulk.Zi_eq v.fl v.est v.sm.s156.κ_nonneg v.sm.s156.p_nonneg v.R2
    (boxes_levels P.odd P.L180 j) v.B.nice_V (fun _ _ => rfl) j 0
  rw [hv]
  unfold sourceRatio gasRatio
  dsimp only
  erw [he,hz,mul_div_assoc,mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem insertionShift_apply (H : Ready W w e) (O : Orbit P e) (n : ℕ)
    (hf : HasCompactSupport f) {i : ℕ} (hi : 0 < i) (x : E3) :
    (insertionShift H O n i f : E3 → ℝ) x =
      ∫ y, fU (scalingDimension e) ((P.L:ℝ)^n)⁻¹ f y *
        Aux.covariance O.S.D ((P.L:ℝ)^i) (y-x) := by
  rw [insertionShift,offset_eval _ i (source_compact P e n hf),source_eq]
  exact integral_congr_ae (ae_of_all _ fun y =>
    congrArg (fU (scalingDimension e) ((P.L:ℝ)^n)⁻¹ f y * ·) (Aux.prefix_eq O hi (y-x)))

end
end ConformalPhi4.Flow.FC.UV.Marked
