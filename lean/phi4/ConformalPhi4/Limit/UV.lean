import ConformalPhi4.Limit.Refined

/-! 所有初始临界轨道一起取极限。只对完整的标量值域用完备性，
不假定余项的规范空间完备。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε}

abbrev Tuned (A : D.Dynamics P ε) := {p : ℝ × ℝ // A.Critical p.1 p.2 ∧ 0 < p.1}
abbrev Index (A : D.Dynamics P ε) := ℕ × Tuned A
abbrev uv (A : D.Dynamics P ε) : Filter (Index A) := atTop ×ˢ ⊤

theorem uv_nonempty (A : D.Dynamics P ε) : Nonempty (Tuned A) := by
  obtain ⟨x,y,m,hx,hxy,h⟩ := A.interval
  obtain ⟨g,hg⟩ := exists_between hxy
  exact ⟨⟨(g,m g),h g hg,hx.trans hg.1⟩⟩

instance uv_neBot (A : D.Dynamics P ε) : (uv A).NeBot := by
  have := uv_nonempty A
  exact Filter.prod_neBot.mpr ⟨inferInstance,inferInstance⟩

def Converges {V : Type*} [TopologicalSpace V] (A : D.Dynamics P ε)
    (F : Index A → V) := ∃ z, Tendsto F (uv A) (𝓝 z)

namespace Converges
variable {V E : Type*} [TopologicalSpace V] [TopologicalSpace E] {F G : Index A → V}

lemma const (v : V) : Converges A (fun _ => v) := ⟨_,tendsto_const_nhds⟩
lemma comp (h : Converges A F) {f : V → E} (hc : Continuous f) :
    Converges A (fun i => f (F i)) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨_,(hc.tendsto x).comp hx⟩
lemma congr (h : Converges A F) (he : ∀ i, F i = G i) : Converges A G := (funext he) ▸ h
lemma add [Add V] [ContinuousAdd V] (h : Converges A F) (k : Converges A G) :
    Converges A (fun i => F i + G i) := ⟨_,h.choose_spec.add k.choose_spec⟩
lemma sub [Sub V] [ContinuousSub V] (h : Converges A F) (k : Converges A G) :
    Converges A (fun i => F i - G i) := ⟨_,h.choose_spec.sub k.choose_spec⟩
lemma mul [Mul V] [ContinuousMul V] (h : Converges A F) (k : Converges A G) :
    Converges A (fun i => F i * G i) := ⟨_,h.choose_spec.mul k.choose_spec⟩
lemma neg [Neg V] [ContinuousNeg V] (h : Converges A F) : Converges A (fun i => -F i) :=
  ⟨_,h.choose_spec.neg⟩
lemma pow [Monoid V] [ContinuousMul V] (h : Converges A F) (m : ℕ) :
    Converges A (fun i => F i ^ m) := ⟨_,h.choose_spec.pow m⟩
lemma cexp {F : Index A → ℂ} (h : Converges A F) : Converges A (fun i => Complex.exp (F i)) :=
  h.comp Complex.continuous_exp
lemma re {F : Index A → ℂ} (h : Converges A F) : Converges A (fun i => (F i).re) :=
  h.comp Complex.continuous_re
lemma ofReal {F : Index A → ℝ} (h : Converges A F) : Converges A (fun i => (F i : ℂ)) :=
  h.comp Complex.continuous_ofReal
lemma sum {ι : Type*} [AddCommMonoid V] [ContinuousAdd V]
    (S : Finset ι) {g : Index A → ι → V} (h : ∀ x ∈ S, Converges A (fun i => g i x)) :
    Converges A (fun i => ∑ x ∈ S, g i x) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert x S hx ih =>
    simp only [sum_insert hx]
    exact (h x (mem_insert_self ..)).add (ih fun y hy => h _ (mem_insert_of_mem hy))
lemma prod {ι : Type*} [CommMonoid V] [ContinuousMul V]
    (S : Finset ι) {g : Index A → ι → V} (h : ∀ x ∈ S, Converges A (fun i => g i x)) :
    Converges A (fun i => ∏ x ∈ S, g i x) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert x S hx ih =>
    simp only [prod_insert hx]
    exact (h x (mem_insert_self ..)).mul (ih fun y hy => h _ (mem_insert_of_mem hy))

lemma integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Index A → Ω → ℂ}
    (h : ∀ ω, Converges A fun i => F i ω) (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    {b : Ω → ℝ} (hb : Integrable b μ) (hd : ∀ i ω, ‖F i ω‖ ≤ b ω) :
    Converges A fun i => ∫ ω, F i ω ∂μ := by
  choose f hf using h
  exact ⟨_,tendsto_integral_filter_of_dominated_convergence (f := f) b
    (Eventually.of_forall hm) (Eventually.of_forall fun i => Eventually.of_forall (hd i)) hb
    (Eventually.of_forall hf)⟩

lemma of_bound {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y] {f : Index A → Y}
    {b : ℝ} (h : ∀ i j, ‖f i - f j‖ ≤ (1-ε)^(min i.1 j.1) * b) :
    Converges A f := by
  unfold Converges
  apply cauchy_map_iff_exists_tendsto.mp
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
  refine ⟨inferInstance,squeeze_zero_norm (fun z => h z.1 z.2) ?_⟩
  have hd : Tendsto (fun i : Index A => i.1) (uv A) atTop := tendsto_fst
  have ht : Tendsto (fun z : Index A × Index A => min z.1.1 z.2.1) (uv A ×ˢ uv A) atTop := by
    refine tendsto_atTop.2 fun n => ?_
    exact ((hd.comp tendsto_fst).eventually (eventually_ge_atTop n)).and
      ((hd.comp tendsto_snd).eventually (eventually_ge_atTop n)) |>.mono fun _ h => le_min h.1 h.2
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by linarith [A.S.small.range.2] : 0 ≤ 1-ε) (by linarith [A.S.small.range.1])
  simpa only [zero_mul] using! (hp.comp ht).mul_const b

end Converges

abbrev track (A : D.Dynamics P ε) (k : ℕ) (i : Index A) :=
  A.path i.2.val.1 i.2.val.2 (i.1+k)
abbrev state (A : D.Dynamics P ε) (k : ℕ) (i : Index A) :=
  A.input i.2.val.1 i.2.val.2 (i.1+k)

private lemma nrm_sym {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
    (x y : State U V) (a b c d : ℝ) : nrm a b c d (x-y) = nrm a b c d (y-x) := by
  unfold nrm
  simp only [Prod.fst_sub,Prod.snd_sub,abs_div,norm_sub_rev x.2.2.1,
    norm_sub_rev x.2.2.2,abs_sub_comm x.1,abs_sub_comm x.2.1]

theorem track_diff (A : D.Dynamics P ε) (k : ℕ) (i j : Index A) :
    A.S.rg.size (track A k i - track A k j) ≤ (1-ε)^(min i.1 j.1) * (1/2) := by
  have h (i j : Index A) (he : j.1 ≤ i.1) :
      A.S.rg.size (track A k i - track A k j) ≤ (1-ε)^j.1 * (1/2) := by
    have ht := A.tail i.2.property.1.1 j.2.property.1.1 (j.1+k) (i.1-j.1)
    rw [show j.1+k+(i.1-j.1) = i.1+k by omega] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by linarith [A.S.small.range.2])
        (by linarith [A.S.small.range.1]) (Nat.le_add_right _ _)) (by norm_num))
  rcases le_total j.1 i.1 with hj|hi
  · rw [min_eq_right hj]; exact h i j hj
  rw [min_eq_left hi]
  unfold RG.size boxNorm
  erw [nrm_sym (track A k i) (track A k j)]
  exact h j i hi

theorem g_limit (A : D.Dynamics P ε) (k : ℕ) :
    Converges A fun i => (state A k i).g := by
  have h : Converges A (fun i => (track A k i).1) := by
    apply Converges.of_bound (b := 1/2*A.S.rg.a)
    intro i j
    rw [Real.norm_eq_abs,← mul_assoc]
    exact (A.S.rg.coord (track A k i-track A k j)).1.trans
      (mul_le_mul_of_nonneg_right (track_diff A k i j) A.S.rg.ap.le)
  exact (Converges.const _).add h.ofReal

theorem m_limit (A : D.Dynamics P ε) (k : ℕ) :
    Converges A fun i => (state A k i).m := by
  have h : Converges A (fun i => (track A k i).2.1) := by
    apply Converges.of_bound (b := 1/2*A.S.rg.b)
    intro i j
    rw [Real.norm_eq_abs,← mul_assoc]
    exact (A.S.rg.coord (track A k i-track A k j)).2.1.trans
      (mul_le_mul_of_nonneg_right (track_diff A k i j) A.S.rg.bp.le)
  exact h.ofReal

end
end ConformalPhi4.Limit
