import ConformalPhi4.WardMobileLong

/-! Contact at any translated source center. The separated summand
already omits the field translation on the distant insertion. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} {q : Track F n odd} (hq : q.Fits b)
  (V : MobileSource A g m C B U M T K n r x f)
variable (S : MobileSetup F U R M T K r x f)
namespace MobileSource

def reading (A : D.Dynamics P ε) (g m : ℝ) (n l r : ℕ) (x : R3) (f : Test) (v : A.RealV) :=
  (mobilePair A g m n l (f ∘ euclid) (mobileSeed A g m n r x f) v.val.val +
    finalValue A g m n l (f ∘ euclid) (mobileInitial A g m n r x f v)) /
      den A g m n l r x f - finalValue A g m n l 0 v.val.val

include S hq in
theorem shift (l : ℕ) (hd : 1 ≤ K * |den A g m n l r x f|) :
    let fee := K*b 0*Abstract.reach P.L ‖x‖ 0
    Abstract.Joined K σ ρ₀ 0 l fee fee
      (den A g m n l r x f * reading A g m n l r x f (q.v 0) -
        (V.c 0 * single q r x f l 0 + V.pair q l 0 - den A g m n l r x f * vacuum q l 0)) := by
  intro fee
  have hn : den A g m n l r x f ≠ 0 := by
    intro hz; rw [hz,abs_zero,mul_zero] at hd; linarith
  obtain ⟨hc,_,_,_,hw,_⟩ := V.early 0 (Nat.succ_pos _)
  have hv : vacuum q l 0 = finalValue A g m n l 0 (q.v 0).val.val := rfl
  have h₁ : V.pair q l 0 =
      mobilePair A g m n l (f ∘ euclid) (mobileSeed A g m n r x f) (q.v 0).val.val := by
    rw [pair,hw]; rfl
  rw [reading,hc,zero_mul,zero_add,hv,h₁,mul_sub,mul_div_cancel₀ _ hn,sub_sub_sub_cancel_right,
    add_sub_cancel_left]
  exact S.ctx.mobile_joined S.test S.radius S.mass_le (q.v 0) (hq 0).1
    S.total S.price S.large S.shift n l

include S hq in
lemma ending (l : ℕ) :
    Z l A g m n l r x f = 1 ∧ single q r x f l l = vacuum q l l := by
  rw [Z,single,vacuum,Nat.sub_self]
  exact S.laws.last S.ctx (mobile_region P x r l).1 (n+l) _ _ (hq l).1

def intersection (A : D.Dynamics P ε) (g m : ℝ) (n l i : ℕ) (f : Test) (Y : Finset Blk) (u : Data A) :=
  finalValue A g m (n+(i+1)) (l-(i+1)) (atSource A f (i+1))
    (contact A g m (n+(i+1)) Y u)

def contactRun (S : MobileSetup F U R M T K r x f)
    (V : MobileSource A g m C B U M T K n r x f)
    (q : Track F n odd) (hq : q.Fits b) (l : ℕ) (hd : 1 ≤ K * |den A g m n l r x f|) :
    Abstract.Contact K σ ρ₀ P.L ‖x‖ odd l V.c V.b V.e b
      (reading A g m n l r x f (q.v 0)) :=
  Abstract.Contact.of_steps (sep P.L r x) q.α (fun i => Z i A g m n l r x f)
    (V.src l) (V.pair q l) (single q r x f l) (vacuum q l) (den A g m n l r x f)
    (fun i => intersection A g m n l i f (mobileRegion P.L x r (i+1))
      (unitMark A g m (n+(i+1)) {Δ₀}))
    (fun i => intersection A g m n l i f (mobileRegion P.L x r (i+1)) (q.v (i+1)).val.val)
    (fun i => intersection A g m n l i f {Δ₀} (V.w (i+1)))
    (persists P r x) hd (V.denominator S l) (V.absent S q l) (no_source S.ctx q l)
    (V.shift hq S l hd) (fun i hi => V.step hq S hi) (ending hq S l).1 (ending hq S l).2
    (V.connected hq S l)

end MobileSource
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
