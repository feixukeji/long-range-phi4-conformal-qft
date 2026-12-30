import ConformalPhi4.Limit.Match

/-! 命题 6.1。实际的裸变分与末端喷射在每个根处相等。
根积分及一致消失对 αx+ξ_b 同时成立。 -/
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Abstract (Budget Infrared SmallEnd)
variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {D : DCutoff}
  {ε g μ K Δ : ℝ} {L : ℕ} {A : D.Dynamics P ε} {f : Test}
  {z : ℕ → ℕ → Law} {r : ℕ → ℕ → ResponseFields}

def HasCut (D : DCutoff) (L : ℕ) (Δ : ℝ) (σ : R3 → ℝ) (f : Test)
    (W : ℕ → ℕ → ℝ) (r : ℕ → ℕ → ResponseFields) :=
  ∃ cut : Abstract.Cut L Δ σ f D.u W (pointT D L r) (pointV L r),
    (∃ J, Budget J (Abstract.shell L Δ) (Abstract.rate L Δ) ∧
      Infrared J (Abstract.shell L Δ) (Abstract.rate L Δ) L cut.ir) ∧
    SmallEnd (Function.swap cut.ir)

structure Proposition61 (D : DCutoff) (L : ℕ) (Δ : ℝ) (f : Test)
    (z : ℕ → ℕ → Law) (r : ℕ → ℕ → ResponseFields) : Prop extends WardFields D L Δ f z r where
  cost : ∀ α b, ∃ J, Budget J (Abstract.shell L Δ) (Abstract.rate L Δ) ∧
    Infrared J (Abstract.shell L Δ) (Abstract.rate L Δ) L (toWardFields.cut α b).ir
  vanishes : ∀ α b, SmallEnd (Function.swap (toWardFields.cut α b).ir)

lemma Proposition61.hasCut (h : Proposition61 D L Δ f z r) (α : ℝ) (b : R3) :
    HasCut D L Δ (coeff α b) f (fun n m => response (z n m) f (direction Δ α b f)) r :=
  ⟨h.toWardFields.cut α b,h.cost α b,h.vanishes α b⟩

theorem Proposition61.dilation (h : Proposition61 D L Δ f z r) :
    HasCut D L Δ (fun _ => 1) f (dilW z Δ f) r := by
  have H := h.hasCut 1 0
  rw [coeff_dil] at H
  exact H

theorem Proposition61.special (h : Proposition61 D L Δ f z r) (b : R3) :
    HasCut D L Δ (fun x => 2 * ⟪b,x⟫) f (specialW z Δ b f) r := by
  have H := h.hasCut 0 b
  rw [coeff_special] at H
  exact H

theorem Input.proposition61 (h : Input D P) (hm : MarkInput D P K) (hK : 0 ≤ K)
    (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4))
    (b₁ : Boosted P 27) (b₂ : Boosted P 81) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ), A.Critical g μ → 0 < g →
    ∀ (γ : ℕ → ℕ → ℕ → Measure Sm),
      (∀ n m q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ n m q)) →
    ∀ (u : ℕ → ℕ → ℕ → Law), (∀ n m q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u n m q)) →
    ∀ z : ℕ → ℕ → Law, (∀ n m, IsProbabilityMeasure (z n m) ∧ WeakLim (u n m) atTop (z n m)) →
    ∀ f : Test, HasCompactSupport f → Proposition61 D P.L (BMS.scalingDimension ε) f z
      (fieldsAt D (BMS.scalingDimension ε) g μ P.L γ f) := by
  obtain ⟨C,_,ht⟩ := h.terminal
  have hu : ∀ᶠ e in 𝓝[>] (0:ℝ), C*e < 1 := eventually_nhdsWithin_of_eventually_nhds
    (((continuous_const.mul continuous_id : Continuous fun x : ℝ => C*x).tendsto 0).eventually_lt_const
      (by norm_num))
  filter_upwards [h.cut hm,h.root_match hm hK hl hw hw' b₁ b₂,h.ir_norm hm hK hl hw hw',h.single,
    ht,hu,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/5)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))] with ε hfam hmatch hn hs ht he hε
  intro A g μ hc hg γ hγ u hu z hz f hf
  have hwf := hfam A g μ hc hg γ hγ u hu z hz f hf
  obtain ⟨R,M,hb⟩ := boundedTest_of_compact hf
  obtain ⟨r,hr⟩ := exists_nat_ge (R+2)
  obtain ⟨J,hj,hj'⟩ := hn A R M hb.2.1 r hr
  have hlo := infrared_cost hs hc hg (ht A g μ hc) he hε.le hb hr hj (fun n => hj' _ _ hc hg n _ hb)
  have cost (α b) := hwf.transfer (hlo α b) (fun n m =>
    ae_of_all _ (hmatch A g μ hc hg n m (γ n m) (hγ n m) R M r hr f hb))
  refine ⟨hwf,cost,fun α b => ?_⟩
  obtain ⟨_,hk,hi⟩ := cost α b
  have hp : Abstract.Range (P.L:ℝ) (BMS.scalingDimension ε) ε :=
    ⟨P.L1,A.S.small.range.1,hε.le,rfl⟩
  exact hi.small hk (zero_lt_one.trans P.L1) hp.ir

end
end ConformalPhi4.Limit
