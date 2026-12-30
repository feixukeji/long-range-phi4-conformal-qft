import ConformalPhi4.Limit.BareJet

/-! 两个生成元共同的截断恒等式。此处下端和 jetDiff 均取裸观测量的表达式。
将 Infrared.cost 从末端转来只需比较每个单根的两种相减喷射。 -/
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume

def pointT (D : DCutoff) (L : ℕ) (r : ℕ → ℕ → ResponseFields) (n m : ℕ) :=
  defectPoint D ((L:ℝ)^n) (r n m)

def pointV (L : ℕ) (r : ℕ → ℕ → ResponseFields) (n m : ℕ) (x : R3) :=
  (r n m).V (barePoint ((L:ℝ)^n) x)

structure WardFields (D : DCutoff) (L : ℕ) (Δ : ℝ) (f : Test)
    (z : ℕ → ℕ → Law) (r : ℕ → ℕ → ResponseFields) : Prop where
  large : 1 ≤ L
  compact : HasCompactSupport f
  regular : ∀ n m, RegularFields (r n m)
  tail : ∀ n m, Tails (r n m) (lowerScale L n m)
  identity : ∀ n m α b, BareIdentity D Δ ((L:ℝ)^n) (lowerScale L n m) f (z n m) (r n m) α b

variable {D : DCutoff} {L : ℕ} {Δ : ℝ} {f : Test} {z : ℕ → ℕ → Law} {r : ℕ → ℕ → ResponseFields}

def WardFields.cut (h : WardFields D L Δ f z r) (α : ℝ) (b : R3) :
    Abstract.Cut L Δ (coeff α b) f D.u (fun n m => response (z n m) f (direction Δ α b f))
      (pointT D L r) (pointV L r) where
  uv n m := bareUpper D Δ ((L:ℝ)^n) (coeff α b) f (r n m).V
  ir n m := bareInfrared D Δ ((L:ℝ)^n) (lowerScale L n m) α b f (r n m)
  jetDiff n m := bareJetDiff D Δ ((L:ℝ)^n) (lowerScale L n m) ((L:ℝ)^m) α b f (r n m)
  identity n m := h.identity n m α b
  upper n m := upper_scale (pow_pos (by exact_mod_cast h.large : (0:ℝ)<L) n) D Δ (coeff α b) f (r n m).V
  lower n m := bare_jet_limit D Δ h.large n m α b h.compact (h.regular n m) (h.tail n m)

def WardFields.dilation (h : WardFields D L Δ f z r) :
    Abstract.Cut L Δ (fun _ => 1) f D.u (dilW z Δ f) (pointT D L r) (pointV L r) :=
  coeff_dil ▸ h.cut 1 0

def WardFields.special (h : WardFields D L Δ f z r) (b : R3) :
    Abstract.Cut L Δ (fun x => 2 * ⟪b,x⟫) f D.u (specialW z Δ b f) (pointT D L r) (pointV L r) :=
  coeff_special b ▸ h.cut 0 b

variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {K ε g μ : ℝ}
  {A : D.Dynamics P ε}

def fieldsAt (D : DCutoff) (Δ g μ : ℝ) (L : ℕ) (γ : ℕ → ℕ → ℕ → Measure Sm)
    (f : Test) (n m : ℕ) := actual D Δ g μ L n m (γ n m) f

theorem Input.cut (h : Input D P) (hm : MarkInput D P K) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ), A.Critical g μ → 0 < g →
    ∀ (γ : ℕ → ℕ → ℕ → Measure Sm),
      (∀ n m q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (γ n m q)) →
    ∀ (u : ℕ → ℕ → ℕ → Law), (∀ n m q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u n m q)) →
    ∀ z : ℕ → ℕ → Law, (∀ n m, IsProbabilityMeasure (z n m) ∧ WeakLim (u n m) atTop (z n m)) →
    ∀ f : Test, HasCompactSupport f → WardFields D P.L (BMS.scalingDimension ε) f z
      (fieldsAt D (BMS.scalingDimension ε) g μ P.L γ f) := by
  filter_upwards [h.bareWard hm] with ε hw
  intro A g μ hc hg γ hγ u hu z hz f hf
  have h' n m := hw A g μ hc hg n m _ (hγ n m) _ (hu n m) _ (hz n m).1 (hz n m).2 f hf
  exact ⟨P.odd.pos,hf,fun n m => (h' n m).1,fun n m => (h' n m).2.1,fun n m => (h' n m).2.2⟩

theorem WardFields.transfer (h : WardFields D P.L (BMS.scalingDimension ε) f z r)
    {d : ℕ} {α : ℝ} {b : R3} (hi : Lower A g μ d f α b)
    (he : ∀ n m, ∀ᵐ x : E3, bareJet D (BMS.scalingDimension ε) ((P.L:ℝ)^n)
      (lowerScale P.L n m) f (r n m) x = rootJet A g μ n d f m x) :
    ∃ J, Abstract.Budget J (s P ε) (decay P ε) ∧
      Abstract.Infrared J (s P ε) (decay P ε) P.L (h.cut α b).ir := by
  have h₀ : (h.cut α b).ir = infrared A g μ d f α b := by
    funext n m
    obtain ⟨_,hv⟩ := bare_jet_integral D (BMS.scalingDimension ε) (lowerScale_pos h.large n m)
      (lowerScale_le h.large n m) (pow_pos (zero_lt_one.trans P.L1) n) (scale_cancel h.large n m)
      α b h.compact (h.regular n m) (h.tail n m)
    refine hv.symm.trans ?_
    unfold infrared jetIntegrand
    congr 2
    exact integral_congr_ae ((he n m).mono fun x hx => congrArg (fun y =>
      (rootNorm D)^2 * coeff α b (((P.L:ℝ)^m) • euclid x) * y) hx)
  rw [h₀]
  exact hi.2.1

end
end ConformalPhi4.Limit
