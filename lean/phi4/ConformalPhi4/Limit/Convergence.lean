import ConformalPhi4.Limit.UniformResponse

/-! 由两级弱极限构造抽象接口中的三个收敛字段。
W 取归一化的实际混合矩，不用端点估计。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Abstract (lap HasExp)
variable {D : DCutoff} {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N}
  {ε g μ K : ℝ} {A : D.Dynamics P ε} {ν : Law}
  {u : ℕ → ℕ → ℕ → Law} {z : ℕ → ℕ → Law}

theorem FamilyLimit.moments (hz : FamilyLimit A (lap ν))
    (hb : ∀ R M : ℝ, 0 ≤ M → ∃ B, FamilyBound A R M B)
    (hs : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    (hu : ∀ n m q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u n m q))
    (hw : ∀ n m, IsProbabilityMeasure (z n m) ∧ WeakLim (u n m) atTop (z n m))
    (hp : IsProbabilityMeasure ν) (hw' : WeakLim (Function.uncurry z) atTop ν) :
    MomentLimit z ν := by
  have h (n m) : HasExp (z n m) ∧ ∀ f : Test, HasCompactSupport f →
      lap (z n m) f = volTransform (u n m) f := by
    have hh q : IsProbabilityMeasure (u n m q) := by
      obtain ⟨_,_,_,_,_,_,h,_⟩ := hu n m q
      exact h
    have := (hw n m).1
    exact (cut_moments hs hc hg (hu n m)).identify (hw n m).2
  have hl : LaplaceLimit (Function.uncurry z) atTop (lap ν) := by
    refine ⟨fun i => (h i.1 i.2).1,fun f hf => ?_⟩
    exact (hz.tendsto hc hg hu hf).congr fun i => ((h i.1 i.2).2 f hf).symm
  refine ⟨hp,fun i => (hw i.1 i.2).1,hw',hl,?_,?_⟩
  · intro R M hM
    obtain ⟨B,hB⟩ := hb R M hM
    refine ⟨|B|+1,by positivity,fun f hf => ?_⟩
    have ht (n m) : 1 ≤ lap (z n m) f ∧ lap (z n m) f ≤ |B|+1 := by
      rw [(h n m).2 f hf.compact]
      obtain ⟨h₁,h₂⟩ := hB g μ hc hg n m _ (hu n m) f hf
      exact ⟨h₁,h₂.trans ((le_abs_self _).trans (lt_add_one _).le)⟩
    exact ⟨⟨ge_of_tendsto (hl.2 f hf.compact) (Eventually.of_forall fun i => (ht i.1 i.2).1),
      le_of_tendsto (hl.2 f hf.compact) (Eventually.of_forall fun i => (ht i.1 i.2).2)⟩,ht⟩
  intro S hS δ hδ
  obtain ⟨l,hl⟩ := hz.uniform hb hs hS δ hδ
  obtain ⟨_,_,_,ht⟩ := hS.bounds
  filter_upwards [eventually_ge_atTop (l,l)] with i hi
  intro f hf
  rw [(h i.1 i.2).2 _ (ht f hf).1.compact]
  exact hl _ _ hc hg _ hi.1 _ hi.2 _ (hu _ _) _ hf

def dilW (z : ℕ → ℕ → Law) (Δ : ℝ) (f : Test) (n m : ℕ) :=
  response (z n m) f (tangent Δ f)

def specialW (z : ℕ → ℕ → Law) (Δ : ℝ) (b : R3) (f : Test) (n m : ℕ) :=
  response (z n m) f (direction Δ 0 b f)

theorem MomentLimit.special (H : MomentLimit z ν) (Δ : ℝ) (b : R3) {f k : Test}
    (hf : HasCompactSupport f) (hk : ∀ x, k x = deltaStar Δ b f x) :
    Abstract.Along ν f k (specialW z Δ b f) := by
  have he : k = direction Δ 0 b f := by
    ext x; rw [hk,direction_apply _ _ _ hf,dual_special]
  have := H.prob
  have := H.probAt
  rw [he] at hk ⊢
  exact special_along H.limit H.weak b hf hk

lemma MomentLimit.bounded (H : MomentLimit z ν) (Δ : ℝ) {f : Test} (hf : HasCompactSupport f) :
    ∃ B : ℝ, ∀ n m, |dilW z Δ f n m| ≤ B := by
  have ht : (0:ℝ) ∈ ({0} : Set ℝ) := rfl
  obtain ⟨R,M,hM,hb⟩ := (scaleLines_tests Δ hf (isCompact_singleton (x := (0:ℝ)))).bounds
  obtain ⟨B,_,hh⟩ := H.bounds R M hM.le
  have hz (f) : Abstract.scale Δ 0 f = f := by ext; simp [Abstract.scale_apply]
  have h₀ := hh _ (hb _ (scaleLines_base Δ f ht)).1
  rw [hz] at h₀
  refine ⟨B+B,fun n m => ?_⟩
  rw [dilW,response,abs_div,abs_of_pos (zero_lt_one.trans_le (h₀.2 n m).1)]
  refine (div_le_self (abs_nonneg _) (h₀.2 n m).1).trans
    (mixed_bound (H.limit.1 (n,m)) hf (direction_compact Δ 1 0 hf) fun c hc => ?_)
  have h₁ := ((hh _ (hb _ (scaleLines_mem Δ f ht hc)).1).2 n m).2
  rwa [hz,hz] at h₁

def MomentLimit.convergence (H : MomentLimit z ν) {X Y V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {L Δ : ℝ} (w : Abstract.WardInput X Y V L Δ ε)
    (hd : w.dilW = dilW z Δ) (hs : w.specialW = specialW z Δ) :
    Abstract.Convergence w ν where
  exp := H.exp
  dilation f hf := by rw [hd]; exact H.dilation Δ hf
  special b f k hf hk := by rw [hs]; exact Or.inr (H.special Δ b hf hk)

theorem Input.convergence (h : Input D P) (hm : MarkInput D P K) (hK : 0 ≤ K)
    (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Law),
      0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧ HasExp ν ∧
      ∀ g ∈ Set.Ioo g₁ g₂, A.Critical g (μc g) ∧
        D.IsLimit (BMS.scalingDimension ε) g (μc g) P.L ν ∧
        ∃ (u : ℕ → ℕ → ℕ → Law) (z : ℕ → ℕ → Law),
          (∀ n m q, D.IsCut (BMS.scalingDimension ε) g (μc g) P.L n m q (u n m q)) ∧
          (∀ n m, IsProbabilityMeasure (z n m) ∧ WeakLim (u n m) atTop (z n m)) ∧
          MomentLimit z ν := by
  filter_upwards [h.isLimit hm hK hl hw hw',h.single] with ε h₁ hs
  intro A
  obtain ⟨x,y,μc,ν,hx,hy,hp,he,hg,hb,hz⟩ := h₁ A
  refine ⟨x,y,μc,ν,hx,hy,hp,he,fun g hgi => ?_⟩
  obtain ⟨hc,hi⟩ := hg _ hgi
  refine ⟨hc,hi,?_⟩
  obtain ⟨u,z,hu,hw,_,hw'⟩ := hi
  exact ⟨u,z,hu,hw,hz.moments hb hs hc (hx.trans hgi.1) hu hw hp hw'⟩

end
end ConformalPhi4.Limit
