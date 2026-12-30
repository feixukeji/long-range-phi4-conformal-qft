import ConformalPhi4.WardBulkQuadratic
import ConformalPhi4.WardBulkRDerivative

/-! The actual differential of the autonomous map in box units.
Only the three physical coordinates vary. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.RG
noncomputable section
open Tiling Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {s : RG} {X : Finset Blk}
variable {u : s.Point} {x y : s.Tangent} {z t : ℂ} (hu : s.size u ≤ 1/4)
  (hx : z ∈ lineDisk (4*‖x‖)) (hy : t ∈ lineDisk (4*‖y‖))
variable {D K C : ℝ} (J : s.Shell) (B : s.Budget J.av D K C)


def boxOut (s : RG) (v : s.Point) : s.Tangent :=
  (v.2.1 / s.b, v.1 / s.a, s.r⁻¹ • v.2.2.1)

def linearBox {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b r θ lam : ℝ) (dg dm : DMap (ℝ × ℝ × V) ℝ)
    (dR : DMap (ℝ × ℝ × V) V) : DMap (ℝ × ℝ × V) (ℝ × ℝ × V) :=
  let p := ContinuousLinearMap.fst ℝ ℝ (ℝ × V)
  let q := (ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V))
  ((b⁻¹) • (lam • (b • p) + dm)).prod
    (((a⁻¹) • (θ • (a • q) + dg)).prod (r⁻¹ • dR))

lemma linearBox_diff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b r θ lam g m : ℝ) {dg dm : DMap (ℝ × ℝ × V) ℝ}
    {dR : DMap (ℝ × ℝ × V) V} {G M : ℝ × ℝ × V → ℝ} {R : ℝ × ℝ × V → V}
    (hg : DAt G dg) (hm : DAt M dm) (hr : DAt R dR) :
    DAt (fun x => ((lam*(m+b*x.1) + M x) / b, (θ*(g+a*x.2.1) + G x) / a, r⁻¹ • R x))
      (linearBox a b r θ lam dg dm dR) := by
  let p := ContinuousLinearMap.fst ℝ ℝ (ℝ × V)
  let q := (ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V))
  have h₁ := (((((p.hasFDerivAt (x := 0)).const_mul b).const_add m).const_mul lam).add hm).const_mul b⁻¹
  have h₂ := (((((q.hasFDerivAt (x := 0)).const_mul a).const_add g).const_mul θ).add hg).const_mul a⁻¹
  simp only [div_eq_inv_mul]
  exact h₁.prodMk (h₂.prodMk (hr.const_smul r⁻¹))

structure Variation (J : s.Shell) (u : s.Point) (K C : ℝ) where
  dg : DMap s.Tangent ℝ
  dm : DMap s.Tangent ℝ
  dR : DMap s.Tangent s.Rem
  quartic : DAt (fun x => J.flow.xi (s.vary u x)) dg
  mass : DAt (fun x => J.flow.rho (s.vary u x)) dm
  rem : DAt (fun x => J.update (s.vary u x)) dR
  g_bound : ∀ x, |dg x| ≤ 4*K*s.r*‖x‖
  m_bound : ∀ x, |dm x| ≤ C*s.ε^(5/2:ℝ)*‖x‖
  R_bound : ∀ x, ‖dR x‖ ≤ 4*s.goalR*‖x‖

include hu B in
theorem Shell.first_variation (hs : s.Traces) : Nonempty (Variation J u K C) := by
  obtain ⟨dg,dm,hg,hm,h₁,h₂⟩ := Shell.physical_scalars hu J B
  obtain ⟨dR,hR,h₃⟩ := Shell.update_derivative hu J B hs
  exact ⟨⟨dg,dm,dR,hg,hm,hR,h₁,h₂,h₃⟩⟩

namespace Variation
variable {J} (v : Variation J u K C)

def map : DMap s.Tangent s.Tangent :=
  linearBox s.a s.b s.r (2-s.q) s.lam v.dg v.dm v.dR

theorem derivative : DAt (fun x => s.boxOut (J.flow.f (s.vary u x))) v.map :=
  linearBox_diff s.a s.b s.r (2-s.q) s.lam u.1 u.2.1 v.quartic v.mass v.rem

theorem formula (x : s.Tangent) :
    v.map x = (s.lam*x.1 + v.dm x / s.b,
      (2-s.q)*x.2.1 + v.dg x / s.a, s.r⁻¹ • v.dR x) := by
  change (s.b⁻¹ * (s.lam * (s.b*x.1) + v.dm x),
    s.a⁻¹ * ((2-s.q) * (s.a*x.2.1) + v.dg x),s.r⁻¹ • v.dR x) = _
  have := s.ap
  have := s.bp
  congr 1
  · field_simp
  congr 1
  field_simp

end Variation
end
end ConformalPhi4.BMS.RG
