import ConformalQFT.RadialGapResponse

/-! The scalar removed at any intermediate scale makes no contribution
to the connected expectation at the final scale. -/

namespace ConformalQFT.Radial.Mark
open MeasureTheory Set Filter Topology ConformalPhi4
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics Dynamics.Frame FSp
open Dynamics.Initial Frame.MobileSource
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {r : ℕ} {R M T : ℝ} {f : ConformalQFT.Test}
local notation "r₀" => Abstract.rate P.L (scalingDimension ε)

lemma ignore_units (F : Dynamics.Frame A g m C B) (n k : ℕ) (v : A.RealV)
    (L : A.RealV → ℝ) (ha : ∀ v w c, L (v + c • w) = L v + c * L w)
    (hz : ∀ i j, i+j = n+k → L (F.neutral i j) = 0) :
    L (evolved F n v k) = L (stripped F n v k) := by
  induction k generalizing L with
  | zero => rfl
  | succ i ih =>
    have hh (j l : ℕ) (hj : j+l = n+i) :
        L (F.freeR (n+i) (F.neutral j l)) = 0 := by
      rw [← hj, ← F.neutral_step]
      exact hz j (l+1) (by omega)
    have he := ih (fun w => L (F.freeR (n+i) w))
      (fun v w c => by rw [map_add, map_smul, ha]) hh
    have h₀ : L (F.unitR (n+i+1)) = 0 := hz (n+i+1) 0 rfl
    rw [evolved, stripped, he, F.identityR, add_comm (F.scalarR _ _ • _), ha, h₀, mul_zero, add_zero]

theorem read_evolved (d : Limit.PointCase F U ν) (hf : BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (ht : Volume.mass (f ∘ euclid) ≤ T) (n k l : ℕ) (v : A.RealV) :
    |reading A g m (n+k+1) l r 0 f (evolved F n v (k+1))| ≤
      3 * charge D U C ε R M T r * (2*C * (r₀^k * Anchored.size v.val)) := by
  have hen := (show TestAt 0 R M f from hf).encloses hr
  have h₀ := den_ne d hf hr (n+k+1) l
  obtain ⟨room,rt,he,_⟩ := d.ready
  have hu (i j : ℕ) (h : i+j = n+k) :
      reading A g m (n+k+1) l r 0 f (F.freeR (n+k) (F.neutral i j)) = 0 := by
    rw [show F.freeR (n+k) (F.neutral i j) = F.neutral i (j+1) by rw [neutral_step, h]]
    exact Limit.reading_neutral room rt he hf.compact hen d.ctx _ _ _ _ (by omega) h₀
  have hlin := d.lin hf.compact hen (n+k+1) l
  have heq := ignore_units F n k v (fun w => reading A g m (n+k+1) l r 0 f (F.freeR (n+k) w))
    (fun x y c => by rw [map_add, map_smul, hlin]) hu
  rw [evolved, heq]
  exact read_bound d hf hr ht _ _ _ ((F.free_spare d.ctx.cp d.ctx.step _ _).mono
    (mul_le_mul_of_nonneg_left (stripped_bound d.ctx n v k) (mul_nonneg zero_le_two d.ctx.cp.le)))

end
end ConformalQFT.Radial.Mark
