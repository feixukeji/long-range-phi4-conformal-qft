import ConformalPhi4.WardResidualCharges

/-! All terms of the local correction when the free image of the
second insertion is split into a scalar and a residual. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 6200000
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
open PairPlan (component)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {odd : Bool} {w d a b e : ℝ}
variable (hC : 0 < C) (hstep : D.MarkedBound P 10 ε C)
  (hj : Ward1.BC j) (ht : mass j ≤ T)
  (Q : Change F k j (sourceBound U.src T))
variable {δ c α r J : ℝ} (hy : y.lev = 0)
  (hg : δ = 0 ∨ BlockGap {Δ₀} {y} δ)
  (hg' : δ = 0 ∨ BlockGap (cover P.L {Δ₀}) (cover P.L {y}) δ)
  (E : Operators A g m C B k y)
  (M : MergeMap A g m k j Δ₀ y (U.cost T * (2:ℝ)^(-δ/2)))
  {a₀ : ℝ} (Z : MergeMap A g m k 0 Δ₀ y a₀)
  {v : RealAt A y} (hv : Parity A (PairPlan.sign odd) v.val.val)
  (h₀ : Anchored.size v.val ≤ r) (h₁ : Spare v.val (J*r))
  (h₂ : |α| ≤ J*r) (ho : odd → α = 0) (hJ : 0 ≤ J)
  {z z' : A.RealV} (hz : A.realEven z = z) (hz' : Anchored.size z.val ≤ unitCap P)
  (hz'' : Spare z'.val a) (u : A.RealV) (hd : |d| ≤ 2*scalarPrice P * Anchored.size u.val)
  (ht' : mass j ≤ T*(Abstract.shell P.L (scalingDimension ε))^i)

def contactPrice (U : PairPlan P) (C J a T : ℝ) :=
  let G := fillPrice P {Δ₀}
  mergePrice U T + changePrice U T * G * J + G * (2*C) +
    J * (G * residualPrice P C a (sourceBound U.src T) T)

lemma contactPrice_pos (U : PairPlan P) (T : ℝ) (hC : 0 < C) (hJ : 0 ≤ J) (ha : 0 ≤ a) :
    0 < contactPrice U C J a T := by
  have := fill_pos P {Δ₀}
  have := mergePrice_pos U T
  have := changePrice_nn U T
  have := residualPrice_pos (P := P) hC ha (sourceBound U.src T) T
  unfold contactPrice; positivity

lemma reverse_gap {x y : Blk} (hg : δ = 0 ∨ BlockGap {x} {y} δ) :
    δ = 0 ∨ BlockGap {y} {x} δ := by
  refine hg.imp_right fun h a ha b hb => ?_
  obtain ⟨i,hi⟩ := h b hb a ha
  exact ⟨i,by rw [abs_sub_comm]; exact hi⟩

def correction (c d α : ℝ) (z u : A.RealV) (v : RealAt A y) (t₀ t₁ t₂ : A.RealV) :=
  incrementR M Z F.critical c z u v + c • Q.map t₀ + -(d • t₁) + -(α • t₂)

include hu hT hC hstep hj ht hy hg hg' hv h₀ h₁ h₂ ho hJ hz hz' hz'' hd ht' in
theorem local_charges (c : ℝ) :
    let V := F.residualStep Q c d z z' u
    let W := contactPrice U C J a T * (2:ℝ)^(-δ/2) * r
    ∃ t₀ t₁ t₂ : A.RealV,
      t₀.val.val = contact A g m k {Δ₀} v.val.val ∧
      t₁.val.val = contact A g m (k+1) {Δ₀} (E.free v.val).val ∧
      t₂.val.val = contact A g m (k+1) {parentMark P.L y} V.val.val ∧
      Charges odd (σ^i) W d c (Anchored.size u.val) (Anchored.size (A.realEven u).val)
        (F.correction Q M Z c d α z u v t₀ t₁ t₂) := by
  intro V W
  have hδ := gap_move hg' (z := parentMark P.L y) rfl
  have hG := fill_pos P {Δ₀}
  have hs₀ := (shell_bounds A).1.le
  have hs₁ := pow_nonneg hs₀ i
  have hs₂ := pow_le_one₀ hs₀ (shell_bounds A).2.le (n := i)
  have hb := apply_nonneg Anchored.size u.val
  have he := apply_nonneg Anchored.size (A.realEven u).val
  have hr := (apply_nonneg _ _).trans h₀
  have hpoly := Wick.single_poly P.L (show Δ₀.lev = 0 from rfl)
  obtain ⟨t₀,he₀,hb₀,_⟩ := collect_spare F.critical hy hpoly F.small F.units hg v h₁ h₁.even
    (mem_union_left _ (mem_singleton_self Δ₀)) k
  have hp₀ : Parity A (PairPlan.sign odd) t₀.val.val := by
    rw [he₀]; exact contact_parity F.critical k hv
  obtain ⟨t₁,he₁,hp₁,hb₁,_⟩ := restored_vector F.critical F.small hC hstep F.units E v hv
    hpoly (mem_union_left _ (mem_singleton_self Δ₀)) hδ
  obtain ⟨t₂,he₂,hb₂⟩ := F.residual_collect hu hT hC hstep hj ht Q u hz hz' hz'' hs₁ hs₂ ht'
    hd rfl (reverse_gap hδ) c
  have H₀ := merge_charges hu hy hj ht hg' M Z F.critical hs₁ ht' d c z u v hz hz' hv
  have H₁ := Q.charges (d := d) (a := c) F hs₁ ht' he hb hp₀ hb₀
  have H₂ := Charges.scalar (d := d) (a := c) ((apply_nonneg _ _).trans hb₁) hs₁ he hb hp₁ hb₁
  have H₃ := hb₂.even_scalar ho
  refine ⟨t₀,t₁,t₂,he₀,he₁,he₂,(((H₀.add H₁).add H₂.neg).add H₃.neg).mono hs₁ hb he ?_⟩
  have hprice := residualPrice_pos (P := P) hC hz''.1 (sourceBound U.src T) T
  have hf : fillPrice P {parentMark P.L y} = fillPrice P {Δ₀} := by simp [fillPrice]
  rw [hf]
  have hM := mergePrice_pos U T
  let D' := (2:ℝ)^(-δ/2)
  let G := fillPrice P {Δ₀}
  let R := residualPrice P C a (sourceBound U.src T) T
  have hD : 0 ≤ D' := by unfold D'; positivity
  calc
    _ ≤ mergePrice U T * D' * r + changePrice U T * (G * D' * (J*r)) +
        G * (2*C) * D' * r + J*r * (G * D' * R) := by
      unfold D' G R
      gcongr
    _ = W := by unfold W D' G R contactPrice; ring

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
