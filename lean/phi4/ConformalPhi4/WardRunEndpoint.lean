import ConformalPhi4.WardRunTerminal

/-! The source path, the denominator at the endpoint and the last
connected estimate use one and the same residual sequence. -/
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
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
variable {R M : ℝ} {r : ℕ} {f : Test}
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    (hc : initialBudget D U M T r ≤ K)
    (hε : EndPoint.Small P ε) (hl : Limits A g m)

def residualData (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (f : Test) (w : ℕ → A.RealV)
    (i : ℕ) : Data A :=
  if i < r+1 then Initial.run A g m n r f i else (w (i-(r+1))).val.val

include F I cuts h room hu hs hT hf hr ht hc in
theorem run_endpoint (n : ℕ) :
    let l := r+1
    let s := Abstract.shell P.L (scalingDimension ε)
    let ρ := Abstract.rate P.L (scalingDimension ε)
    ∃ c b e : ℕ → ℝ, ∃ w : ℕ → A.RealV,
      Abstract.Source K s ρ c b e ∧ |c 0| + b 0 ≤ K ∧
      (∀ i < l, c i = 0 ∧ b i = prefixPrice D U M T r ∧ e i = prefixPrice D U M T r) ∧
      (∀ i, b (l+i) = Anchored.size (w i).val ∧
        e (l+i) = Anchored.size (A.realEven (w i)).val ∧
        (c (l+i) • F.neutral (n+l) i + w i).val.val = Initial.run A g m n r f (l+i)) ∧
      ∀ i, let q := residualData A g m n r f w i;
        AtZero A q (e i) ∧
        (terminal A g m (n+i) (Initial.run A g m n r f i)).re =
          c i + (terminal A g m (n+i) q).re := by
  intro l s ρ
  obtain ⟨c,b,e,ha,h₀,h₁,w,hw⟩ := F.source_sequence I cuts h room hu hs hT hf hr ht hc n
  refine ⟨c,b,e,w,ha,h₀,h₁,fun i => ⟨(hw i).1,(hw i).2.1,(hw i).2.2.1⟩,?_⟩
  intro i
  dsimp only
  by_cases hi : i < l
  · rw [residualData,if_pos hi,(h₁ i hi).1,(h₁ i hi).2.2,zero_add]
    exact ⟨F.early_zero hu hf hr ht n i hi,rfl⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
  have hr' : residualData A g m n r f w (l+a) = (w a).val.val := by
    rw [residualData,if_neg hi,Nat.add_sub_cancel_left]
  rw [hr',(hw a).2.1,← (hw a).2.2.1,← Nat.add_assoc]
  refine ⟨late_zero _,?_⟩
  let L := terminalMap A (I.bound (n+l+a))
  change L (c (l+a) • F.neutral (n+l) a + w a) = c (l+a) + L (w a)
  have hu' : L (F.neutral (n+l) a) = 1 := F.neutral_value h _ _
  rw [map_add,map_smul,hu',smul_eq_mul,mul_one]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
