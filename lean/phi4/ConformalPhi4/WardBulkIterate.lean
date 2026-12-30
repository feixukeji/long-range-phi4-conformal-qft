import ConformalPhi4.WardBulkTrack

/-! The derivative cocycle differentiates the actual finite iterate at
fixed initial kernel. Each intermediate remainder stays in the original
real remainder space. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.RG
noncomputable section
open Tiling Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {s : RG} {X : Finset Blk}
open Dichotomy

def increment (J : s.Shell) (u : s.Point) (x : s.Tangent) :=
  s.boxOut (J.flow.f (s.vary u x)) - s.boxOut (J.flow.f (s.vary u 0))

lemma increment_zero (J : s.Shell) (u : s.Point) : increment J u 0 = 0 := by
  rw [increment,vary_zero,sub_self]

lemma inverse_diff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : ℝ} (ha : a ≠ 0)
    (x y : V) : x + a • (a⁻¹ • y - a⁻¹ • x) = y := by
  rw [smul_sub,smul_inv_smul₀ ha,smul_inv_smul₀ ha]; abel

theorem step_increment (J : s.Shell) (u : s.Point) (x : s.Tangent) :
    s.vary (J.flow.f u) (increment J u x) = J.flow.f (s.vary u x) := by
  let v := J.flow.f u
  let w := J.flow.f (s.vary u x)
  have hk : w.2.2.2 = v.2.2.2 := by
    change J.flow.v0 + J.flow.lin (u.2.2.2 + 0) = J.flow.v0 + J.flow.lin u.2.2.2
    rw [add_zero]
  rw [increment,vary_zero]
  change s.vary v (s.boxOut w - s.boxOut v) = w
  have ha := s.ap
  have hb := s.bp
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change v.1 + s.a*(w.1/s.a - v.1/s.a) = w.1
    field_simp; ring
  · change v.2.1 + s.b*(w.2.1/s.b-v.2.1/s.b) = w.2.1
    field_simp; ring
  · change v.2.2.1 + s.r • (s.r⁻¹ • w.2.2.1 - s.r⁻¹ • v.2.2.1) = w.2.2.1
    exact inverse_diff s.rp.ne' v.2.2.1 w.2.2.1
  change v.2.2.2 + 0 = w.2.2.2
  rw [add_zero,hk]

def responsePath (J : s.Shell) (u : s.Point) : ℕ → s.Tangent → s.Tangent
  | 0 => id
  | n+1 => increment J (J.flow.f^[n] u) ∘ responsePath J u n

theorem response_exact (J : s.Shell) (u : s.Point) (n : ℕ) (x : s.Tangent) :
    s.vary (J.flow.f^[n] u) (responsePath J u n x) = J.flow.f^[n] (s.vary u x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',responsePath,Function.comp_apply,
      step_increment,ih]

theorem response_zero (J : s.Shell) (u : s.Point) (n : ℕ) :
    responsePath J u n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [responsePath,Function.comp_apply,ih,increment_zero]

lemma DAt.next {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → E} {a b : DMap E E} (hf : DAt f a) (hg : DAt g b) (hz : g 0 = 0) :
    DAt ((fun x => f x - f 0) ∘ g) (a.comp b) := by
  have h : HasFDerivAt (fun x => f x - f 0) a (g 0) := hz.symm ▸ hf.sub_const (f 0)
  exact h.comp _ hg

lemma DAt.start {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ a : DMap E E, DAt id a ∧ Flow.FC.DCutoff.Dynamics.Critical.forget a = LinearMap.id :=
  ⟨ContinuousLinearMap.id ℝ E,hasFDerivAt_id _,rfl⟩

def compose {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : DMap E E) : DMap E E :=
  a.comp b

end
end ConformalPhi4.BMS.RG

open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}
open Dichotomy

namespace Critical
variable (H : A.Critical g m)

theorem tangent_iterate (n : ℕ) :
    ∃ d : RG.DMap A.Tangent A.Tangent, RG.DAt (RG.responsePath A.J (A.start g m) n) d ∧
      forget d = it H.tangent n := by
  induction n with
  | zero => exact RG.DAt.start
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := ih
    refine ⟨RG.compose (H.variation n).map d,?_,?_⟩
    · exact RG.DAt.next (H.derivative n) hd (RG.response_zero _ _ n)
    change _ = (H.tangent n).comp (it H.tangent n)
    rw [← he]
    rfl

end Critical
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
