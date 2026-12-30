import ConformalPhi4.Limit.Profile

/-! 不更换单位代表。用 f=0 的同一对接式把无源单位沿真实一步推进。
其末端值恒为一，故投影的幅度不退化。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C K b c γ : ℝ} {A : D.Dynamics P ε} {n : ℕ}

def amp (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (w : Center A) :=
  (amplitude A g μ n w.val).re

lemma amp_bound (hc : A.Critical g μ) (he : P.A * ε ≤ 1) (hp : price P * ε ≤ Real.log 2)
    (n : ℕ) (w : Center A) : |amp A g μ n w| ≤ 4*normH w :=
  (Complex.abs_re_le_norm _).trans (amplitude_bound hc he hp n w)

lemma real_sub {w u : Center A} (hw : RealMark A w.val) (hu : RealMark A u.val) (r : ℝ) :
    RealMark A (w-r • u).val := by
  intro X φ
  change conj (w.val X φ - r • u.val X φ) = _
  simp only [Submodule.coe_sub,Submodule.coe_smul_of_tower,Pi.sub_apply,Pi.smul_apply,Complex.real_smul,map_sub,map_mul,Complex.conj_ofReal,hw X,hu X]

lemma real_step (hc : A.Critical g μ) (n : ℕ) (j : E3 → ℝ) {w : Data A}
    (hw : RealMark A w) : RealMark A (step A g μ n j w) := by
  intro X φ
  unfold step relabelRemainder
  split
  · exact real_oneMark hc _ _ hw _ _
  · simp

lemma step_remainder (hp : ProjectionEstimate D P ε K c) (hr : D.RestBound P 10 ε b)
    (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (hK : 0 ≤ K) (hb : 0 ≤ b)
    {x y e : Center A} (hx : RealMark A x.val) (hy : y.val = step A g μ n 0 x.val)
    (heq : e.val = shape A g μ n)
    (hγ : γ = scalingDimension ε ∨ (Parity A 1 x.val ∧ γ = 2*scalingDimension ε)) :
    normH (y - amp A g μ n x • e) ≤ loss P.L K b ε γ * normH x := by
  have hγ' : γ = scalingDimension ε ∨
      (Parity A 1 (values (A.representative x)) ∧ γ = 2*scalingDimension ε) := by
    unfold values; rw [Dynamics.rep_eq]; exact hγ
  have ht := projection_free hp hr hc he n (center_input x)
    (by rw [center_cover]; simp) hK hb hγ'
  unfold values at ht
  rw [Dynamics.rep_eq] at ht
  let F := oneMark A g μ n 0 x.val - constantTerm A g μ n x.val
  have hf (X) (_ : IsPoly P.L 1 X) : ContDiff ℝ 9 (F X) := by
    obtain ⟨H,T,_,hT⟩ := center_line hc he n x
    unfold F
    rw [hT]
    exact ((T.regular_marked _).sub (constant_regular A g μ n x.val X)).fixed.smooth 0
  have hu : (y - amp A g μ n x • e).val = relabelRemainder P.L 0 1 F := by
    change y.val - (amplitude A g μ n x.val).re • e.val = _
    rw [hy,heq,← project_shape g μ n x hx]
    funext X φ
    simp only [F,step,relabelRemainder,Pi.sub_apply]
    split <;> simp
  have h : large A 0 0 P.κ (y-amp A g μ n x • e).val ≤
      ENNReal.ofReal (loss P.L K b ε γ) * large A 0 0 P.κ x.val := by
    unfold large
    rw [hu,relabelRemainder_globalFieldNorm P.odd.pos _ _ _ hf]
    exact ht
  have hε := A.S.small.range.1
  have hl : 0 ≤ loss P.L K b ε γ := by unfold loss; positivity
  rw [size_val,size_val,← ENNReal.ofReal_mul hl,← mul_assoc] at h
  exact le_of_mul_le_mul_right ((ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hl (normH_nonneg x)) (base_pos P).le)).mp h) (base_pos P)

lemma source_zero (L : ℕ) (Δ : ℝ) (i : ℕ) : sourceAt L Δ 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sourceAt_succ,ih]; funext x; simp [nextSource]

lemma unit_read (hs : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    (n i : ℕ) :
    (terminal A g μ (n+i) (propagate A g μ n 0 (unitMark A g μ n {origin 0}) i)).re = 1 := by
  choose u hu using fun q => D.exists_cut (scalingDimension ε) P.odd.pos hg μ n i q
  have h0 : HasCompactSupport ((0:Test) : R3 → ℝ) := HasCompactSupport.zero
  have hB : Encloses {origin 0} 0 := by simp [Encloses]
  have hH : IsShift D (scalingDimension ε) ((P.L:ℝ)^n) 0 0 := by
    intro x; simp
  have hv := hs A g μ hg hc n i 0 h0 _ (center_poly P 0) hB _ hH u hu
  have hp : ∀ q, IsProbabilityMeasure (u q) := by
    intro q
    obtain ⟨_,_,_,_,_,_,h,_⟩ := hu q
    exact h
  have h : transform A g μ n i {origin 0} 0 0 = 1 := by
    refine tendsto_nhds_unique hv (tendsto_const_nhds.congr fun q => ?_)
    simp
  have he : move A 0 (unitMark A g μ n {origin 0}) = unitMark A g μ n {origin 0} := by
    funext X φ; simp [move]
  have hz : ((0:Test) : R3 → ℝ) ∘ euclid = 0 := rfl
  simpa only [transform,variance,show ∀ x, (0:Test) x = 0 from fun _ => rfl,zero_mul,mul_zero,integral_zero,
    zero_div,Real.exp_zero,one_mul,run,he,hz] using h

lemma neutral_start (hc : A.Critical g μ) (he : P.A*ε ≤ 1)
    (hs : P.starCost * ε^(9/4:ℝ) ≤ 1) (hu : 27 * bulkCost A ≤ Real.log 2)
    (n : ℕ) : ∃ u : Center A, u.val = unitMark A g μ n {origin 0} ∧ normH u ≤ 4 := by
  obtain ⟨ha,hb⟩ := unit_bound hc he n (center_poly P 0)
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  let u : Center A := ⟨unitMark A g μ n {origin 0},ha.1,
    fun X hx => ha.2.1 X (fun h => hx (h (mem_singleton_self _))),ha.2.2,hn,
    ne_top_of_le_ne_top hn (star_le_large A hs _ _)⟩
  refine ⟨u,rfl,?_⟩
  apply le_of_mul_le_mul_right _ (base_pos P)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (base_pos P).le)).mp
  rw [← size_val]
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have ht := (Real.exp_le_exp.mpr hu).trans_eq (Real.exp_log (by norm_num))
  simp only [unitCost,card_singleton,Nat.cast_one,one_mul,pow_one,base]
  nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (P.L:ℝ)^5)]

theorem neutral_path (h : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    (he : P.A*ε ≤ 1) (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (hu : 27 * bulkCost A ≤ Real.log 2) (n : ℕ)
    {C c : ℝ} (src : SourceEstimate D P ε 0 C) (sh : ShiftEstimate D P ε c) :
    ∃ u : ℕ → Center A, normH (u 0) ≤ 4 ∧
      (∀ i, (u (i+1)).val = step A g μ (n+i) 0 (u i).val) ∧
      (∀ i, RealMark A (u i).val ∧ read A g μ (n+i) (u i) = 1) ∧
      ∀ i, (u i).val = propagate A g μ n 0 (unitMark A g μ n {origin 0}) i := by
  obtain ⟨v,hv,hv'⟩ := neutral_start hc he hs hu n
  choose F hF using fun i (w : Center A) => step_exists src sh hc (n+i) w
    (located_zero _) (by simp [mass])
  let u := Nat.rec (motive := fun _ => Center A) v F
  have hh (i) : (u (i+1)).val = step A g μ (n+i) 0 (u i).val := hF i _
  have eq (i) : (u i).val = propagate A g μ n 0 (unitMark A g μ n {origin 0}) i := by
    induction i with
    | zero => exact hv
    | succ i ih => rw [hh,propagate,ih,source_zero]; rfl
  refine ⟨u,hv',hh,(fun i => ?_),eq⟩
  unfold read
  rw [eq]
  exact ⟨real_propagate hc _ _ (real_unit hc n _) _,unit_read h hc hg n i⟩

end
end ConformalPhi4.Limit
