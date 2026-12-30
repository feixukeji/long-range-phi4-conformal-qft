import ConformalPhi4.Limit.Moments
import ConformalPhi4.Limit.Terminal
import ConformalPhi4.WeakConv

/-! 紧性加紧支 Laplace 变换收敛给出全部有界连续函数的弱收敛。
两级极限使用同一判据，不要求第二级有迭代极限。 -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Abstract (lap HasExp)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {ν : ι → Law} {μ η : Law}
  {Z : Test → ℝ}

theorem laplace_unique [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (h : HasExp μ)
    (he : ∀ f : Test, HasCompactSupport f → lap μ f = lap η f) : μ = η := by
  apply Determined.ext_charFun_cs
  intro x hx
  have hx' (a : ℝ) : HasCompactSupport (a • x : Test) :=
    HasCompactSupport.smul_left (f := fun _ => a) hx
  let X := fun φ : Field R3 => φ x
  have eX : integrableExpSet X μ = Set.univ := by
    ext a
    simp only [integrableExpSet,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    simpa [X] using h _ (hx' a)
  have eq : mgf X μ = mgf X η := by
    funext a
    simpa [mgf,X,Abstract.lap] using he _ (hx' a)
  have hchar := eqOn_complexMGF_of_mgf eq (show Complex.I ∈
    {z : ℂ | z.re ∈ interior (integrableExpSet X μ)} by simp [eX])
  simp only [complexMGF,mul_comm Complex.I] at hchar
  exact hchar

theorem LaplaceLimit.weak [∀ i, IsProbabilityMeasure (ν i)] (h : LaplaceLimit ν l Z)
    (ht : IsTightMeasureSet (Set.range ν)) :
    ∃ μ : Law, IsProbabilityMeasure μ ∧ WeakLim ν l μ ∧ HasExp μ ∧
      ∀ f : Test, HasCompactSupport f → lap μ f = Z f := by
  let p : ι → ProbabilityMeasure (Field R3) := fun i => ⟨ν i,inferInstance⟩
  have hc : IsCompact (closure (Set.range p)) := by
    apply isCompact_closure_of_isTightMeasureSet
    refine ht.subset ?_
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact Set.mem_range_self i
  have hm : ∀ᶠ i in l, p i ∈ closure (Set.range p) :=
    Eventually.of_forall fun _ => subset_closure (Set.mem_range_self _)
  have hi (v : ProbabilityMeasure (Field R3)) (hv : MapClusterPt v l p) :
      HasExp v ∧ ∀ f : Test, HasCompactSupport f → lap v f = Z f := by
    obtain ⟨u,hu,hv⟩ := mapClusterPt_iff_ultrafilter.mp hv
    have h' : LaplaceLimit ν u Z :=
      ⟨h.1,fun f hf => (h.2 f hf).mono_left hu⟩
    exact h'.identify fun F => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hv F
  obtain ⟨v,_,hv⟩ := hc.exists_mapClusterPt_of_frequently hm.frequently
  have hv' := hi v hv
  have hs : Tendsto p l (𝓝 v) := by
    refine hc.tendsto_nhds_of_unique_mapClusterPt hm fun w _ hw => ?_
    have : IsProbabilityMeasure w.val := w.2
    have : IsProbabilityMeasure v.val := v.2
    exact Subtype.ext (laplace_unique (μ := w.val) (η := v.val) (hi w hw).1 fun f hf =>
      ((hi w hw).2 f hf).trans (hv'.2 f hf).symm)
  exact ⟨v,v.2,fun F => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hs F,hv'⟩

variable {D : DCutoff} {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N}
  {ε g μ₀ : ℝ} {A : D.Dynamics P ε}

def volTransform (u : ℕ → Law) (f : Test) := limUnder atTop fun q => lap (u q) f

theorem cut_moments (h : SingleFormula D P ε) (hc : A.Critical g μ₀) (hg : 0 < g)
    {n m : ℕ} {u : ℕ → Law}
    (hu : ∀ q, D.IsCut (BMS.scalingDimension ε) g μ₀ P.L n m q (u q)) :
    LaplaceLimit u atTop (volTransform u) := by
  constructor
  · intro q f hf
    obtain ⟨γ,hγ⟩ := D.exists_gaussian (BMS.scalingDimension ε) P.odd.pos (n+m) q
    exact (cut_laplace P.odd.pos hg (hu q) hγ hf).1
  · intro f hf
    obtain ⟨z,hz⟩ := fixed_exists h hc hg n m hf hu
    change Tendsto (fun q => lap (u q) f) atTop (𝓝 z) at hz
    rw [volTransform,hz.limUnder_eq]; exact hz

theorem cut_weak (h : SingleFormula D P ε) (hc : A.Critical g μ₀) (hg : 0 < g)
    {n m : ℕ} {u : ℕ → Law}
    (hu : ∀ q, D.IsCut (BMS.scalingDimension ε) g μ₀ P.L n m q (u q))
    (ht : IsTightMeasureSet (Set.range u)) :
    ∃ v : Law, IsProbabilityMeasure v ∧ WeakLim u atTop v ∧ HasExp v ∧
      ∀ f : Test, HasCompactSupport f → lap v f = volTransform u f := by
  have hp : ∀ q, IsProbabilityMeasure (u q) := by
    intro q
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := hu q
    exact hp
  exact (cut_moments h hc hg hu).weak ht

theorem joint_weak (h : SingleFormula D P ε) (hc : A.Critical g μ₀) (hg : 0 < g)
    {u : ℕ → ℕ → ℕ → Law}
    (hu : ∀ n m q, D.IsCut (BMS.scalingDimension ε) g μ₀ P.L n m q (u n m q))
    (ht : ∀ n m, IsTightMeasureSet (Set.range (u n m)))
    (ht' : ∀ v : ℕ → ℕ → Law, (∀ n m, IsProbabilityMeasure (v n m) ∧
      WeakLim (u n m) atTop (v n m)) → IsTightMeasureSet (Set.range (Function.uncurry v)))
    (hj : ∀ f : Test, HasCompactSupport f → Tendsto
      (fun p : ℕ × ℕ => volTransform (u p.1 p.2) f) atTop (𝓝 (Z f))) :
    ∃ v : Law, D.IsLimit (BMS.scalingDimension ε) g μ₀ P.L v ∧
      IsProbabilityMeasure v ∧ HasExp v ∧ ∀ f : Test, HasCompactSupport f → lap v f = Z f := by
  choose v hv hw he hz using fun n m => cut_weak h hc hg (hu n m) (ht n m)
  have hp (p : ℕ × ℕ) : IsProbabilityMeasure (Function.uncurry v p) := hv _ _
  have hy : ∀ n m, IsProbabilityMeasure (v n m) ∧ WeakLim (u n m) atTop (v n m) :=
    fun n m => ⟨hv n m,hw n m⟩
  have hl : LaplaceLimit (Function.uncurry v) atTop Z :=
    ⟨fun p => he p.1 p.2,fun f hf => (hj f hf).congr fun p => (hz p.1 p.2 f hf).symm⟩
  obtain ⟨w,hw',hwv,hex,hz'⟩ := hl.weak (ht' v hy)
  exact ⟨w,⟨u,v,hu,hy,hw',hwv⟩,hw',hex,hz'⟩

theorem common_law {I : Set ℝ} (hI : I.Nonempty) {L : ℕ} {Δ : ℝ} {m : ℝ → ℝ}
    (h : ∀ g ∈ I, ∃ v : Law, D.IsLimit Δ g (m g) L v ∧ IsProbabilityMeasure v ∧
      HasExp v ∧ ∀ f : Test, HasCompactSupport f → lap v f = Z f) :
    ∃ v : Law, IsProbabilityMeasure v ∧ HasExp v ∧ (∀ g ∈ I, D.IsLimit Δ g (m g) L v) ∧
      ∀ f : Test, HasCompactSupport f → lap v f = Z f := by
  obtain ⟨g,hg⟩ := hI
  obtain ⟨v,_,hv,he,hz⟩ := h g hg
  refine ⟨v,hv,he,fun b hb => ?_,hz⟩
  obtain ⟨w,hw,hp,_,hz'⟩ := h b hb
  have e : v = w := laplace_unique he fun f hf => (hz f hf).trans (hz' f hf).symm
  rwa [e]

end
end ConformalPhi4.Limit
