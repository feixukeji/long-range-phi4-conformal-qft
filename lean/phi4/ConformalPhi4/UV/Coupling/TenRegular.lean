import ConformalPhi4.UV.Coupling.Norm
import ConformalPhi4.WardBulkLocalChange

/-! 将 BMSIntegralJet、WardActivityTrace 和 WardActivityQ 中的迹空间论证
用于十阶。核的 L∞ 常数这里只用来证明每一层的正则性。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace TenRegular
variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace α]

def BoundedTen (μ : Measure α) (f : E → α → ℂ) : Prop :=
  ∃ F : E → Lp ℂ ∞ μ, ContDiff ℝ 10 F ∧ ∀ x, (F x : α → ℂ) =ᵐ[μ] f x

namespace BoundedTen
variable {μ : Measure α} {f g : E → α → ℂ}

theorem congr (h : BoundedTen μ f) (he : ∀ x, f x =ᵐ[μ] g x) :
    BoundedTen μ g := by
  obtain ⟨F,hF,hf⟩ := h
  exact ⟨F,hF,fun x => (hf x).trans (he x)⟩

theorem const_fun {u : α → ℂ} (hu : MemLp u ∞ μ) : BoundedTen μ (fun _ : E => u) :=
  ⟨fun _ => hu.toLp u, contDiff_const, fun _ => hu.coeFn_toLp⟩

theorem const (c : ℂ) : BoundedTen μ (fun (_ : E) (_ : α) => c) :=
  const_fun (memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (Filter.Eventually.of_forall fun _ => le_rfl))

theorem add (hf : BoundedTen μ f) (hg : BoundedTen μ g) :
    BoundedTen μ (fun v x => f v x + g v x) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  exact ⟨fun v => F v + G v,hF.add hG,fun x => (Lp.coeFn_add _ _).trans ((hf x).add (hg x))⟩

theorem sub (hf : BoundedTen μ f) (hg : BoundedTen μ g) :
    BoundedTen μ (fun v x => f v x - g v x) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  exact ⟨fun v => F v - G v,hF.sub hG,fun x => (Lp.coeFn_sub _ _).trans ((hf x).sub (hg x))⟩

theorem mul (hf : BoundedTen μ f) (hg : BoundedTen μ g) :
    BoundedTen μ (fun v x => f v x * g v x) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  let B := ContinuousLinearMap.mul ℝ ℂ
  let T := B.holderL μ ∞ ∞ ∞
  exact ⟨fun x => T (F x) (G x), (T.contDiff.comp hF).clm_apply hG,
    fun x => (B.coeFn_holder (r := ∞) (F x) (G x)).trans ((hf x).mul (hg x))⟩

theorem pow (hf : BoundedTen μ f) (n : ℕ) : BoundedTen μ (fun v x => f v x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} (S : Finset ι) {u : ι → E → α → ℂ} (hu : ∀ i ∈ S, BoundedTen μ (u i)) :
    BoundedTen μ (fun v x => ∑ i ∈ S, u i v x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu _ (Finset.mem_insert_self _ _)).add (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem weighted (h : BoundedTen μ f) {w : α → ℂ} (hw : Integrable w μ) :
    ContDiff ℝ 10 fun v => ∫ x, w x * f v x ∂μ := by
  obtain ⟨F,hF,hf⟩ := h
  let W := hw.toL1 w
  let B := ContinuousLinearMap.mul ℝ ℂ
  let T := B.lpPairing μ 1 ∞ W
  have he : (fun v => ∫ x, w x * f v x ∂μ) = T ∘ F := by
    funext v
    rw [Function.comp_apply,show T = B.lpPairing μ 1 ∞ W from rfl,B.lpPairing_eq_integral]
    exact integral_congr_ae ((hw.coeFn_toL1.symm).mul (hf v).symm)
  rw [he]
  exact T.contDiff.comp hF

theorem integral [IsFiniteMeasure μ] (h : BoundedTen μ f) :
    ContDiff ℝ 10 fun v => ∫ x, f v x ∂μ := by
  simpa only [one_mul] using h.weighted (integrable_const (1:ℂ))

theorem linear [IsFiniteMeasure μ] {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ v, AEStronglyMeasurable (f v) μ)
    (ha : ∀ u v, f (u+v) =ᵐ[μ] f u + f v)
    (hs : ∀ (c : ℝ) v, f (c • v) =ᵐ[μ] c • f v)
    (hb : ∀ v, ∀ᵐ x ∂μ, ‖f v x‖ ≤ C * ‖v‖) : BoundedTen μ f := by
  have hl (v : E) := memLp_top_of_bound (hm v) _ (hb v)
  let F : E →ₗ[ℝ] Lp ℂ ∞ μ :=
    { toFun v := (hl v).toLp (f v)
      map_add' u v := by
        apply Lp.ext
        exact ((hl _).coeFn_toLp.trans (ha _ _)).trans
          ((((hl u).coeFn_toLp.add (hl v).coeFn_toLp).symm).trans (Lp.coeFn_add _ _).symm)
      map_smul' c v := by
        apply Lp.ext
        exact ((hl _).coeFn_toLp.trans (hs _ _)).trans
          ((((hl v).coeFn_toLp.const_smul c).symm).trans (Lp.coeFn_smul _ _).symm) }
  have hF (v) : ‖F v‖ ≤ C * ‖v‖ := by
    have hh : ∀ᵐ x ∂μ, ‖F v x‖ ≤ C * ‖v‖ := by
      filter_upwards [(hl v).coeFn_toLp, hb v] with x hx hh
      exact (congrArg norm hx).trans_le hh
    simpa using Lp.norm_le_of_ae_bound (mul_nonneg hc (norm_nonneg _)) hh
  exact ⟨F,(F.mkContinuous C hF).contDiff,fun v => (hl v).coeFn_toLp⟩

end BoundedTen
variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => BMS.Field σ hσ X
local notation "semiX" => directionNorm σ hσ X

def Good (f : V → ℂ) := UniformJets semiX 10 (fun _ : Unit => f)

def make {f : V → ℂ}
    (hf : UniformJets semiX 10 (fun _ : Unit => f)) : Order.Activity 10 σ hσ X where
  toFun := f
  smooth := hf.smooth ()
  finiteSharp j hj x := by
    obtain ⟨b,_,hb⟩ := (hf.tests j hj).bd x
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun u => ENNReal.ofReal_le_ofReal (hb ((),u)))
  continuousSharp j hj x := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε he => ?_
    obtain ⟨δ,_,hδ,hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
    filter_upwards [(hf.tests j hj).cont x δ (ENNReal.ofReal_pos.mp hδ)] with y hy
    exact (iSup_le fun u => ENNReal.ofReal_le_ofReal (hy ((),u))).trans hδε.le


theorem of_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : V →L[ℝ] F) (ht : ∀ v, ‖T v‖ ≤ directionNorm σ hσ X v)
    {f : F → ℂ} (hf : ContDiff ℝ 10 f) : Good (f ∘ T) := by
  let p := directionNorm σ hσ X
  have h (j : ℕ) (A : F [×j]→L[ℝ] ℂ) (u : Fin j → Dir p) :
      ‖A (fun i => T (u i).val)‖ ≤ ‖A‖ :=
    (A.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => (ht _).trans (u i).property)))
  refine ⟨fun _ => hf.comp T.contDiff,fun j hj => ?_⟩
  have he (u : Unit × (Fin j → Dir p)) (x) :
      tested p j (fun _ : Unit => f ∘ T) u x =
        iteratedFDeriv ℝ j f (T x) (fun i => T (u.2 i).val) := by
    unfold tested
    rw [T.iteratedFDeriv_comp_right hf _ (by exact_mod_cast hj)]; rfl
  refine ⟨fun x => ⟨‖iteratedFDeriv ℝ j f (T x)‖,norm_nonneg _,fun u => ?_⟩,fun x ε hε => ?_⟩
  · rw [he]; exact h _ _ _
  · have hc := (contDiff_nat_iff_continuous_differentiable.mp hf).1 j hj
    filter_upwards [((hc.comp T.continuous).tendsto x).eventually
      (Metric.ball_mem_nhds _ hε)] with y hy u
    rw [he,he]
    rw [dist_eq_norm] at hy
    exact (h _ (iteratedFDeriv ℝ j f (T y) - iteratedFDeriv ℝ j f (T x)) u.2).trans hy.le


theorem of_traces (B : TraceBound σ hσ X)
    {f : TraceSpace X → ℂ} (hf : ContDiff ℝ 10 f) : Good (fun v : V => f (traces σ hσ X v)) := by
  obtain ⟨C,_,hc⟩ := B
  exact of_comp ((traces σ hσ X).mkContinuous C fun v => (norm_traces v).trans (hc v))
    norm_traces hf


lemma trace_ten {l : Blk} (x : X) (a : {a // a ∈ mi 2}) (u : E3 → E3) (hu : Continuous u)
    (he : ∀ y ∈ cb l, u y ∈ cube x.val.pos) :
    BoundedTen (volume.restrict (cb l))
      (fun w : TraceSpace X => fun y => (readTrace w x a (u y) : ℂ)) := by
  apply BoundedTen.linear (C := 1) zero_le_one
  · intro w
    have hc : ContinuousOn (readTrace w x a) (cube x.val.pos) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (w x a).continuous.congr fun y => by
        simp [readTrace,y.property]
    exact (Complex.continuous_ofReal.comp_continuousOn
      (hc.comp hu.continuousOn he)).aestronglyMeasurable (cb_meas l)
  · intro v w
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    simp [readTrace,he y hy]
  · intro c v
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    simp [readTrace,he y hy,Complex.real_smul]
  · intro v
    filter_upwards [ae_restrict_mem (cb_meas l)] with y hy
    rw [Complex.norm_real,readTrace,dif_pos (he y hy),one_mul]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans
      ((norm_le_pi_norm (v x) a).trans (norm_le_pi_norm v x))

theorem potential_ten (B : TraceBound σ hσ X)
    {Y : Set E3} (hy : MeasurableSet Y) (g m : ℂ) (c : ℝ) :
    Good (potential (hσ := hσ) (X := X) Y g m c) := by
  let W := fun t : ℝ => g * (wick4 c t : ℂ) + m * (wick2 c t : ℂ)
  let f := fun w : TraceSpace X => ∑ x : X, ∫ y in cb x.val,
    Y.indicator (fun _ => (1:ℂ)) y * W (readTrace w x (zeroIndex 2) y)
  have he : potential (hσ := hσ) (X := X) Y g m c = fun φ => f (traces σ hσ X φ) := by
    funext φ
    unfold potential f
    refine sum_congr rfl fun x _ => ?_
    rw [← Measure.restrict_restrict hy,← integral_indicator hy]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (cb_meas x.val)] with y hy'
    by_cases h : y ∈ Y
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,one_mul,read_traces _ _ _ (cb_sub_cube hy')]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,zero_mul]
  rw [he]
  apply of_traces B
  refine ContDiff.sum fun x _ => ?_
  have ht := trace_ten (l := x.val) x (zeroIndex 2) id continuous_id (fun _ hy => cb_sub_cube hy)
  have h₂ := (ht.pow 2).sub (BoundedTen.const (c : ℂ))
  have h₄ := ((ht.pow 4).sub ((BoundedTen.const (6 * (c:ℂ))).mul (ht.pow 2))).add
    (BoundedTen.const (3 * (c:ℂ)^2))
  have h := ((BoundedTen.const g).mul h₄).add ((BoundedTen.const m).mul h₂)
  have hw : Integrable (Y.indicator (fun _ => (1:ℂ))) (volume.restrict (cb x.val)) :=
    (integrable_const _).indicator hy
  simpa only [W,wick4,wick2,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_pow,id_eq] using h.weighted hw


lemma pair_ten (X : Finset Blk) (u : E3 × E3 → E3) (hu : Continuous u) :
    BoundedTen (volume.restrict (tX X)) (fun w : TraceSpace X => fun z => (trField w (u z) : ℂ)) := by
  have := finite_pair_volume X
  simp only [trField,Complex.ofReal_sum]
  apply BoundedTen.sum
  intro x _
  apply BoundedTen.linear (C := 1) zero_le_one
  · intro v
    let s := u ⁻¹' cb x.val
    have hs : MeasurableSet s := (cb_meas _).preimage hu.measurable
    have he : (fun z => (cb x.val).indicator (readTrace v x (zeroIndex 2)) (u z)) =
        s.indicator (fun z => readTrace v x (zeroIndex 2) (u z)) := by
      funext z; by_cases hz : u z ∈ cb x.val <;> simp [s,hz]
    apply Complex.continuous_ofReal.comp_aestronglyMeasurable
    rw [he]
    have hc : ContinuousOn (readTrace v x (zeroIndex 2)) (cube x.val.pos) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (v x (zeroIndex 2)).continuous.congr fun y => by simp [readTrace,y.property]
    exact ((aemeasurable_indicator_iff hs).mpr ((hc.comp hu.continuousOn (fun _ hy =>
      cb_sub_cube hy)).aestronglyMeasurable hs).aemeasurable).aestronglyMeasurable
  · intro v w
    exact Eventually.of_forall fun z => by
      by_cases hz : u z ∈ cb x.val
      · simp [hz,readTrace,cb_sub_cube hz]
      · simp [hz]
  · intro c v
    exact Eventually.of_forall fun z => by
      by_cases hz : u z ∈ cb x.val
      · simp [hz,readTrace,cb_sub_cube hz,Complex.real_smul]
      · simp [hz]
  · intro v
    refine Eventually.of_forall fun z => ?_
    by_cases hz : u z ∈ cb x.val
    · rw [Complex.norm_real,Set.indicator_of_mem hz,readTrace,dif_pos (cb_sub_cube hz),one_mul]
      exact (ContinuousMap.norm_coe_le_norm _ _).trans
        ((norm_le_pi_norm (v x) _).trans (norm_le_pi_norm v x))
    · simp [hz]

set_option maxHeartbeats 1400000 in
theorem Q_ten (B : TraceBound σ hσ X) (j : ℕ) (g : ℂ) {C : E3 → ℝ}
    {w : WeightedKernels} (hw : FiniteKernel w)
    (hc : MemLp (fun z : E3 × E3 => (C (z.1-z.2) : ℂ)) ∞ (volume.restrict (tX X))) :
    Good (localQ (hσ := hσ) (X := X) L j g C w) := by
  by_cases hX : IsPoly L j X
  swap
  · unfold localQ; simp only [if_neg hX]; exact of_traces B (f := fun _ => 0) contDiff_const
  let f := fun φ : TraceSpace X => g^2 * ∫ z in tX X,
    let u := trField φ z.1
    let v := trField φ z.2
    let y := z.1 - z.2
    let r : R3 := WithLp.toLp 2 y
    8 * w.rep 0 r * (W33 u v (C 0) (C y) : ℂ) -
      18 * w.rep 1 r * (W22 u v (C 0) (C y) : ℂ) -
      24 * w.rep 2 r * (W11 u v (C 0) (C y) : ℂ)
  have he : localQ (hσ := hσ) (X := X) L j g C w = fun x => f (traces σ hσ X x) := by
    funext x
    simp only [f,localQ,if_pos hX,trField_eq]
  rw [he]
  apply of_traces B
  have := finite_pair_volume X
  have hu := pair_ten X Prod.fst continuous_fst
  have hv := pair_ten X Prod.snd continuous_snd
  have hr := BoundedTen.const_fun (E := TraceSpace X) hc
  have hb (p : Fin 3) := BoundedTen.const_fun (E := TraceSpace X) (hw.pair (X := X) p)
  unfold f W33 W22 W11
  push_cast
  apply contDiff_const.mul
  apply BoundedTen.integral
  repeat' first
    | exact hu
    | exact hv
    | exact hr
    | exact hb _
    | exact BoundedTen.const _
    | apply BoundedTen.add
    | apply BoundedTen.sub
    | apply BoundedTen.mul

theorem cell_ten (B : TraceBound σ hσ X) (g m : ℂ) (c : ℝ) :
    Good (cellFactor (hσ := hσ) (X := X) g m c) := by
  have hc := of_traces B (f := fun _ => (-1:ℂ)) contDiff_const
  have h := (UniformJets.mul hc (potential_ten B MeasurableSet.univ g m c)).singleton_exp
  simpa only [cellFactor,neg_one_mul] using! h

theorem qFactor_ten (B : TraceBound σ hσ X) (j : ℕ) (g m : ℂ) {C : E3 → ℝ}
    {w : WeightedKernels} (hw : FiniteKernel w)
    (hc : MemLp (fun z : E3 × E3 => (C (z.1-z.2) : ℂ)) ∞ (volume.restrict (tX X))) :
    Good (fun φ : V => localQ L j g C w φ * cellFactor g m (C 0) φ) :=
  UniformJets.mul (Q_ten B j g hw hc) (cell_ten B g m (C 0))

end TenRegular

end
end ConformalPhi4.Flow.FC.UV.Coupling

