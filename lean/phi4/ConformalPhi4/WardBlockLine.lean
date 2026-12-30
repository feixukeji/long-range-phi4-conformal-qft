import ConformalPhi4.WardBlockTorus

/-! Propagate an affine change of the periodic gas with one fixed
anchor. The area of the torus is unrestricted at the end of the prefix. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {y : Blk} {X : Finset Blk} {n l r : ℕ} {f : Test}

open FluctuationLaw Extraction Ins
variable [NeZero P.L]
variable (d : WardCase F U ν)
include d in
theorem WardCase.early_root (k : ℕ) (v : RootChange A g m k) (j i : ℕ) :
    ∀ᶠ q in atTop, ∀ φ ∈ periodicSet ↑(q+3:ℕ),
      Route A q i (early A q i (insertF A g m (k+j) (periodicFree A g m k v j)) φ)
        (emptyVac A g m q (k+j) i *
          insertF A g m (k+(j+i)) (periodicFree A g m k v (j+i)) (q+3) φ) := by
  obtain ⟨room,_,he,_⟩ := d.ready
  have hc := F.critical
  induction i generalizing j with
  | zero =>
    refine Eventually.of_forall fun q φ _ => ?_
    rw [Route,early,emptyVac,one_mul,shrink_zero,add_zero]; rfl
  | succ i ih =>
    obtain ⟨b,hb⟩ := (d.periodic_shift k j v).fits.next_bound
    have ht : Tendsto (fun q => sideAt P.L q i) atTop atTop := tendsto_atTop_mono
      (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos q i)) tendsto_id
    filter_upwards [ih (j+1),ht.eventually hb,eventually_ge_atTop 26] with q hq hw hq' φ hp
    let a := sideAt P.L q i
    have h₀ : 29 ≤ a := le_trans (by omega : 29 ≤ q+3) (sideAt_ge P.odd.pos q i)
    let w := periodicFree A g m k v j (a*P.L)
    have hj := Volume.located_zero {Δ₀}
    have hu := hw.1.controlled
    have hs := hw.2.source P.odd hj
    have hx := hw.2 _ (mem_singleton_self Δ₀)
    rw [emptyVac,mul_assoc,show j+(i+1)=j+1+i by omega]
    refine early_step A hp (F := density₁ (a*P.L) A g m (k+j) 0 w)
      (G := insertF A g m (k+(j+1)) (periodicFree A g m k v (j+1)) a)
      (hq φ hp) (fun _ h => int₁ h₀ hc (k+j) room.triple he h hu hj.1 hs hx) ?_
    intro ψ hψ
    have hh := density₁_step h₀ hc (k+j) room.triple he hψ hu hj.1 hs hx
    rw [next_zero,gain_zero,one_mul] at hh
    rw [periodicFree]
    exact hh

def evolvedLine (A : D.Dynamics P ε) (g m : ℝ) (k i : ℕ) (v : RootChange A g m k) (t : ℝ) :
    Volume.Cylinder := fun a _ φ =>
  Volume.run A (a-3) i (early A (a-3) i (v.line t) φ) /
    emptyVac A g m (a-3) k i

include d in
theorem WardCase.evolved_eq (k i : ℕ) (v : RootChange A g m k) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ ∈ periodicSet a, ∀ t : ℝ,
      evolvedLine A g m k i v t a φ =
        density₀ a A g m (k+i) φ + (t:ℂ) * density₁ a A g m (k+i) 0
          (periodicFree A g m k v i a) φ := by
  have hlim : Tendsto (fun a : ℕ => a - 3) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n+3)).mono fun _ h => by omega
  filter_upwards [hlim.eventually (d.early_root k v 0 i),eventually_ge_atTop 29] with a hv ha
  obtain ⟨q,rfl⟩ : ∃ q, a = q+3 := ⟨a-3,by omega⟩
  simp only [Nat.add_sub_cancel,zero_add,add_zero] at hv
  intro _ φ hφ t
  have hb := early_bulk d.ready.1 d.ready.2.2.1 F.critical ha hφ k i
  have h := hb.add ((hv φ hφ).mul t)
  have hh := h.congr (G := early A q i (v.line t) φ)
    (fun ζ _ => (v.affine t _ _).symm)
  rw [evolvedLine,Nat.add_sub_cancel,hh.value,div_eq_iff (emptyVac_ne A g m q k i)]
  unfold insertF
  ring

end
end ConformalPhi4.Limit
