import ConformalPhi4.WardPrefixBill
import ConformalPhi4.WardEarlyPieces

/-! A projected insertion in the finite prefix, followed as far
as the endpoint. All price factors are independent of both depths. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4000000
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
open BoxStep
variable {l : ℕ} {K₀ K₂ : ℝ} (ops : LinearSteps A g m K₀ K₂ C B)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (hε : EndPoint.Small P ε) (hl : Limits A g m) (hy : y.lev = 0)
variable {r : ℕ} {R M : ℝ} {b α J : ℝ} {f : Test}
  (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (ht₀ : mass (f ∘ euclid) ≤ T)
  (laws : PrefixLaws A g m) (hsp : D.BulkSpare P 10 ε)
  {x : R3} (hx : x.ofLp ∈ cube y.pos)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)

def shortPrice (U : PairPlan P) (T J : ℝ) (r : ℕ) :=
  earlyPrice U T (r+2) * collisionPrice U T J * reachPrice r

include F I cuts h room hu hs hT hK ops hε hl hy hf hr ht₀ laws hsp hx in
theorem prefix_pieces (hi : i < r+1) (n l : ℕ) (odd : Bool)
    (E : Operators A g m C B (n+i) (anchorAt P.L y i))
    (v : RealAt A (anchorAt P.L y i)) (v' : RealAt A (parentMark P.L (anchorAt P.L y i)))
    (he : (E.free v.val).val = v'.val.val + α • unitMark A g m (n+i+1)
      {parentMark P.L (anchorAt P.L y i)})
    (hv : Anchored.size v.val ≤ b) (hα : |α| ≤ J*b) (hJ : 0 ≤ J)
    (hk : (P.L:ℝ)^(r+2) ≤ K) (hk' : shortPrice U T J r ≤ K) :
    let j := sourceAt P.L (scalingDimension ε) (f ∘ euclid) i
    let a := prefixPrice D U M T r
    Abstract.Pieces K σ ρ₀ i l odd (K*b*Abstract.reach P.L ‖x‖ i) 0 0 a a
      (earlyDelta A g m (n+i) (l-(i+1)) j (Initial.run A g m n r f i) v v' α) := by
  intro j a
  have hgap := cover_gap P.odd (by have := P.L180; omega) hx r i
  obtain ⟨hw,⟨w,hew,hw'⟩,hb⟩ := F.prefix_input hu hf hr ht₀ n i hi
  rw [← hew] at hb hw ⊢
  have hj := (encloses_blocks hr hf.1).located hf.compact
  have hp := located_iterate hj P.odd (scalingDimension ε) i
  have ha : 0 ≤ a := by have := start_pos D P M r; unfold a prefixPrice; positivity
  obtain ⟨z,hz₀,hz₁,hz₂⟩ := F.prefix_bill I hu hs hT ops (mass_le ht₀ A i) hε hl
    (anchor_level P.L hy i) hw' hw ha hb hp laws E he hsp hv hα hJ hgap (l-(i+1))
  have hbox := isPoly_blockAtLayer (j := 0) P.odd.pos (cover_poly P.odd hw'.1)
  obtain ⟨u,hu',hinput⟩ := input_of_mark (v := z) (by rw [regionAt_succ]; exact hbox) hz₀
  have h₀ : RealData (values u) := by rw [hu']; exact z.property
  have h₁ := hinput.double (Or.inl rfl)
  have h₂ : Volume.large A 0 0 (2*P.κ) (values u) ≤ ENNReal.ofReal (Anchored.size z.val) := by
    rw [hu',Anchored.size_eq]; exact large_double (Or.inl rfl)
  let t := r+2-(i+1)
  have ht₁ : (i+1)+t = r+2 := by unfold t; omega
  have ht₂ : 0 < t := by unfold t; omega
  have hq := F.early_joined I cuts h room hu hs hT hK hj ht₀ h₁ h₀
    (apply_nonneg _ _) h₂ n (l-(i+1)) ht₂ (by omega) (by rw [ht₁]; exact hk)
  have hread : earlyRead A g m n (i+1) (l-(i+1)) (f ∘ euclid) (values u) =
      result A g m (n+i+1) (l-(i+1)) (nextSource P.L (scalingDimension ε) j) z := by
    rw [earlyRead,earlyPath,hu',sourceAt_succ,← Nat.add_assoc n i 1]; rfl
  rw [hread] at hq
  rw [hz₂]
  have hk₀ := zero_le_one.trans ((price_one _ _ _).trans hK)
  have hn : 0 ≤ Abstract.reach P.L ‖x‖ i := by unfold Abstract.reach; positivity
  have hb' := (apply_nonneg _ _).trans hv
  refine early_pieces_of_joined odd _ 0 a 0 (shell_bounds A).1.le ha (by positivity) ?_ hq
  have hprice := collisionPrice_pos U T hJ
  have hpr : 0 ≤ reachPrice r := by unfold reachPrice; positivity
  have hD := reach_bound P.odd.pos r i x (i+1) le_rfl
  have he' : earlyPrice U T t ≤ earlyPrice U T (r+2) :=
    pow_le_pow_right₀ (le_max_left _ _) (by omega)
  have ht' := earlyPrice_pos U T (r+2)
  calc
    _ ≤ earlyPrice U T (r+2) *
        (collisionPrice U T J * (2:ℝ)^(-clearance P.L r x (i+1)/2) * a * b) :=
      mul_le_mul he' hz₁ (apply_nonneg _ _) ht'.le
    _ ≤ earlyPrice U T (r+2) *
        (collisionPrice U T J * (reachPrice r * Abstract.reach P.L ‖x‖ i) * a * b) := by gcongr
    _ = shortPrice U T J r * b * Abstract.reach P.L ‖x‖ i * a := by unfold shortPrice; ring
    _ ≤ _ := by gcongr

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
