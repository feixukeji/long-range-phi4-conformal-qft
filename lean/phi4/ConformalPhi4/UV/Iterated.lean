import ConformalPhi4.UV.Statement
import ConformalPhi4.TheoremFPremises

/-! 两个滤子上的极限。整数指标只在推论里使用。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace ConformalPhi4.Flow.FC.UV

variable {ρ : Mollifier R3} {g m a Δ L : ℝ} {ha : 0 < a} {π ν : Law}

theorem weak_char {ι : Type*} {l : Filter ι} {u : ι → Law}
    (hp : ∀ i, IsProbabilityMeasure (u i)) (hν : IsProbabilityMeasure ν)
    (h : WeakLim u l ν) (f : 𝓢(R3, ℝ)) :
    Tendsto (fun i => ∫ φ : Field R3, Complex.exp (φ f * Complex.I) ∂(u i))
      l (𝓝 (∫ φ : Field R3, Complex.exp (φ f * Complex.I) ∂ν)) := by
  let v : ι → ProbabilityMeasure (Field R3) := fun i => ⟨u i,hp i⟩
  have ht : Tendsto v l (𝓝 (⟨ν,hν⟩ : ProbabilityMeasure (Field R3))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h
  exact ((WeakConv.char_meas_cont f).tendsto _).comp ht

theorem weak_unique {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → Law}
    (hu : ∀ i, IsProbabilityMeasure (u i)) (hp : IsProbabilityMeasure π)
    (hn : IsProbabilityMeasure ν) (h : WeakLim u l π) (h' : WeakLim u l ν) : π = ν :=
  FieldBorel.ext_charFun fun f =>
    tendsto_nhds_unique (weak_char hu hp h f) (weak_char hu hn h' f)

theorem Cut.prob {b : ℝ} {χ : IRCutoff R3} (h : Cut Δ ρ χ g m ha b ν) :
    IsProbabilityMeasure ν := by
  obtain ⟨_,_,_,_,_,p,_⟩ := h
  exact p

theorem IR.unique (h : IR Δ ρ g m ha π) (h' : IR Δ ρ g m ha ν) : π = ν := by
  let b (n : ℕ) := (n : ℝ) + 1
  have hb : ∀ n, 0 < b n := fun n => by unfold b; positivity
  have ht : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨⟨u,hu⟩,hlim⟩ := h.2 irCutoff b hb ht
  exact weak_unique (fun i => (hu i).prob) h.1 h'.1 (hlim u hu)
    ((h'.2 irCutoff b hb ht).2 u hu)

theorem IR.exists_cut (h : IR Δ ρ g m ha π) (χ : IRCutoff R3) {b : ℝ} (hb : 0 < b) :
    ∃ μ, Cut Δ ρ χ g m ha b μ := by
  obtain ⟨u, hu⟩ := (h.2 χ (fun n => (n:ℝ) + b) (fun _ => by positivity)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).1
  exact ⟨u 0,by simpa using hu 0⟩

theorem zpow_top (hL : 1 < L) : Tendsto (fun z : ℤ => L ^ z) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hL).eventually_ge_atTop b).exists
  filter_upwards [eventually_ge_atTop (n : ℤ)] with z hz
  exact hn.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hL.le hz)

theorem zpow_bot (hL : 1 < L) : Tendsto (fun z : ℤ => L ^ z) atBot (𝓝 0) := by
  simpa only [Function.comp_def,Pi.inv_def,zpow_neg,inv_inv] using
    ((zpow_top hL).comp tendsto_neg_atBot_atTop).inv_tendsto_atTop

theorem IR.geometric (h : IR Δ ρ g m ha π) (χ : IRCutoff R3) (hL : 1 < L) :
    ∃ u : ℤ → Law, (∀ z, Cut Δ ρ χ g m ha (L^z) (u z)) ∧ WeakLim u atTop π := by
  have hp := zero_lt_one.trans hL
  choose u hu using fun z : ℤ => h.exists_cut χ (zpow_pos hp z)
  refine ⟨u,hu,fun G => tendsto_iff_seq_tendsto.2 fun z hz => ?_⟩
  exact (h.2 χ (fun n => L ^ z n) (fun n => zpow_pos hp _) ((zpow_top hL).comp hz)).2
    (u ∘ z) (fun n => hu _) G

theorem AtCoupling.iterated (h : AtCoupling Δ ρ g m ν) (χ : IRCutoff R3)
    (hL : 1 < L) : IsIteratedLimit Δ ρ χ L hL g m ν := by
  have hp := zero_lt_one.trans hL
  choose p hpi using fun r : ℤ => h.1 _ (zpow_pos hp r)
  choose u hu ht using fun r : ℤ => (hpi r).geometric χ hL
  refine ⟨u,p,?_,fun r => ⟨(hpi r).1,ht r⟩,h.2.1,fun G => ?_⟩
  · intro r s
    rw [show Module.finrank ℝ R3 = 3 by simp]
    push_cast
    exact hu r s
  · refine tendsto_iff_seq_tendsto.2 fun r hr => ?_
    exact h.2.2 (fun n => L ^ r n) (fun _ => zpow_pos hp _) ((zpow_bot hL).comp hr)
      (p ∘ r) (fun n => hpi _) G

theorem Window.conjecture (h : Window Δ ρ ν) (hs : IsScaleInvariantField Δ ν)
    (hn : NonGaussian ν) : Conjecture1At Δ ρ ν := by
  obtain ⟨g₁,g₂,μc,hg,hg',hi⟩ := h
  exact ⟨⟨g₁,g₂,μc,hg,hg',fun g h χ _ hL => (hi g h).iterated χ hL⟩,hs,hn⟩

end ConformalPhi4.Flow.FC.UV
