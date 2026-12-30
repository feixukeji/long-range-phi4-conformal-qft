import ConformalPhi4.WardPairUpdate
import ConformalPhi4.WardContactSymm

/-! Reducing scalar subtraction at the moving anchor to collection
of its unit against a single other mark. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4200000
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
variable {δ a₀ : ℝ} (Q : Change F k j (sourceBound U.src T)) (E : Operators A g m C B k y)
    (M : MergeMap A g m k j Δ₀ y (U.cost T * (2:ℝ)^(-δ/2))) (Z : MergeMap A g m k 0 Δ₀ y a₀)
variable {c d α : ℝ} {w w' : A.RealV} {v : RealAt A y} {v' : RealAt A (parentMark P.L y)}

def Collects (g m : ℝ) (k l : ℕ) (p : E3 → ℝ) (Y : RealAt A y) (w : A.RealV) :=
  pairValue g m k l p w Y + finalValue A g m k l p (contact A g m k {y} w.val.val) =
    result A g m k l p w

include F in
lemma single_unit (Y : RealAt A y) (hY : Y.val.val = unitMark A g m k {y})
    (h₀ : Collects g m k l j Y (F.unitR k)) :
    F.singleValue k l j Y = result A g m k l j (F.unitR k) := by
  have he : contact A g m k {Δ₀} Y.val.val =
      contact A g m k {y} (F.unitR k).val.val := by
    rw [hY,F.unit_data,contact_comm]
  rw [singleValue,he]
  exact h₀

include F I hu hs hT ops hj ht hε hl hy in
lemma pair_split (k l : ℕ) (w : A.RealV) (u v : RealAt A y) (a : ℝ) :
    pairValue g m k l j w (u+a • v) =
      pairValue g m k l j w u + a * pairValue g m k l j w v := by
  obtain ⟨N',hN⟩ := F.pair_linear I hu hs hT ops hj ht hε hl hy k l
  have he (t : RealAt A y) : pairValue g m k l j w t = N' w t := (hN w t).symm
  simp only [he,map_add,map_smul,smul_eq_mul]

include F I hu hs hT ops hj ht hε hl hy in
lemma single_split (k l : ℕ) (u v : RealAt A y) (a : ℝ)
    {s t : ℝ} (hs' : Spare u.val s) (ht' : Spare v.val t) :
    F.singleValue k l j (u+a • v) = F.singleValue k l j u + a * F.singleValue k l j v := by
  have hbox := Wick.single_poly P.L (show Δ₀.lev = 0 from rfl)
  obtain ⟨u',hu',_⟩ := collect_spare F.critical hy hbox F.small F.units (Or.inl rfl)
    u hs' hs'.even (mem_union_left _ (mem_singleton_self Δ₀)) k
  obtain ⟨v',hv',_⟩ := collect_spare F.critical hy hbox F.small F.units (Or.inl rfl)
    v ht' ht'.even (mem_union_left _ (mem_singleton_self Δ₀)) k
  have he : (u'+a • v').val.val = contact A g m k {Δ₀} (u+a • v).val.val := by
    let L := collectMap A g m k {Δ₀}
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,hu',hv']
    change L u.val.val + a • L v.val.val = L (u.val.val+a • v.val.val)
    rw [map_add,map_smul]
  obtain ⟨R,hR⟩ := F.remaining I hu hs hT hj ht k l
  have hr (w : A.RealV) : finalValue A g m k l j w.val.val = R w := (hR w).symm
  have hp := F.pair_split I hu hs hT ops hj ht hε hl hy k l (F.unitR k) u v a
  have hq : finalValue A g m k l j (contact A g m k {Δ₀} (u+a • v).val.val) =
      finalValue A g m k l j (contact A g m k {Δ₀} u.val.val) +
        a * finalValue A g m k l j (contact A g m k {Δ₀} v.val.val) := by
    rw [← he,← hu',← hv',hr,hr,hr,map_add,map_smul,smul_eq_mul]
  unfold singleValue
  rw [hp,hq]; ring

include F I hu hs hT ops hj ht hε hl in
theorem split_unit (l : ℕ) (Y : RealAt A (parentMark P.L y))
    (hY : Y.val.val = unitMark A g m (k+1) {parentMark P.L y})
    {s t : ℝ} (hv : Spare v'.val s) (hY' : Spare Y.val t)
    (he : other F.critical E rfl v = v' + α • Y)
    (h₀ : Collects g m (k+1) l j Y (F.unitR (k+1)))
    (h₁ : Collects g m (k+1) l j Y w') :
    F.Split E l j v α v' w' := by
  unfold Split
  dsimp only
  rw [he,F.single_split I hu hs hT ops hj ht hε hl rfl _ _ _ _ _ hv hY',
    F.single_unit _ hY h₀,F.pair_split I hu hs hT ops hj ht hε hl rfl]
  refine ⟨rfl,?_⟩
  unfold Collects at h₁
  rw [← h₁]; ring

lemma split_zero (l : ℕ) (v : RealAt A y) (w : A.RealV) :
    F.Split E l j v 0 (other F.critical E rfl v) w := by simp [Split]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
