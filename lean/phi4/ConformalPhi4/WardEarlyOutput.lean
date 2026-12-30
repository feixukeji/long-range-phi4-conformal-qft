import ConformalPhi4.WardRunTerminal

/-! A mark formed during the finite prefix can still be followed
from its actual time of birth. -/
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
variable {r l : ℕ} {w : Family A} {a : ℝ}
    (hj : Located (blocks r) j) (ht : mass j ≤ T)
    (hw : Volume.Input A (2*P.κ) (regionAt P.L (blocks r) i) w)
    (hr : RealData (values w)) (ha : 0 ≤ a)
    (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)

def earlyPath (A : D.Dynamics P ε) (g m : ℝ) (n i : ℕ) (j : E3 → ℝ) (w : Data A) :=
  propagate A g m (n+i) (sourceAt P.L (scalingDimension ε) j i) w

def earlyPrice (U : PairPlan P) (T : ℝ) (l : ℕ) :=
  max 1 (stepPrice U T) ^ l

lemma earlyPrice_pos (U : PairPlan P) (T : ℝ) (l : ℕ) : 0 < earlyPrice U T l :=
  pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _

lemma region_add (L : ℕ) (S : Finset Blk) (i l : ℕ) :
    regionAt L (regionAt L S i) l = regionAt L S (i+l) := by
  rw [Nat.add_comm,regionAt,regionAt,regionAt,Function.iterate_add_apply]

include F hu hj ht hw hr ha hb in
theorem early_output (n t : ℕ) (ht' : t ≤ l) :
    let u := earlyPath A g m n i j (values w) t
    let κ := if t = 0 then 2*P.κ else P.κ
    let b := earlyPrice U T l * a
    RealData u ∧ (∃ q : Family A, values q = u ∧
      Volume.Input A κ (regionAt P.L (blocks r) (i+t)) q) ∧
      Volume.large A 0 0 κ u ≤ ENNReal.ofReal b ∧ AtZero A u b := by
  intro u κ b
  have hs' := located_iterate hj P.odd (scalingDimension ε) i
  obtain ⟨⟨q,hq,hq'⟩,hf⟩ := finite_steps F.critical hu hs' (mass_le ht A i) (n+i) hw t
  rw [region_add] at hq'
  have hr' : RealData u := propagate_real F.critical hr _ _ _
  have hp := step_pos U T
  have he := earlyPrice_pos U T l
  have hf' : Volume.large A 0 0 κ u ≤ ENNReal.ofReal b := by
    unfold b
    rw [ENNReal.ofReal_mul he.le]
    refine hf.trans (mul_le_mul ?_ hb zero_le zero_le)
    rw [← ENNReal.ofReal_pow hp.le]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hp.le (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) ht'))
  have hv := hq'.2.1
  rw [hq] at hv
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := hu.mode.2.trans (pow_le_one₀ A.S.small.range.1.le hε')
  exact ⟨hr',⟨q,hq,hq'⟩,hf',terminal_lift hv (central_block P r (i+t)) hr' (mul_nonneg he.le ha)
    ((star_le_large A h₀ _ _).trans hf')⟩

include F hu hj ht hw hr ha hb in
theorem early_center (n : ℕ) (h₁ : 0 < l) (h₂ : r ≤ i+l) :
    ∃ v : A.RealV, v.val.val = earlyPath A g m n i j (values w) l ∧
      Anchored.size v.val ≤ earlyPrice U T l * a := by
  obtain ⟨hr',⟨u,hu',hv⟩,hf,_⟩ := F.early_output hu hj ht hw hr ha hb n l le_rfl
  rw [centered P h₂,if_neg h₁.ne'] at hv
  rw [if_neg h₁.ne'] at hf
  let z := hv.vector (mem_singleton_self Δ₀)
  have hz : z.val = earlyPath A g m n i j (values w) l := hu'
  refine ⟨⟨z,by change RealData z.val; rw [hz]; exact hr'⟩,hz,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (earlyPrice_pos U T l).le ha)).mp
  rw [Anchored.size_eq]
  exact hz.symm ▸ hf

include F I in
lemma AtZero.bound {u : Data A} (k : ℕ) (hu' : AtZero A u a) :
    |(terminal A g m k u).re| ≤ a := by
  obtain ⟨z,hz,ha'⟩ := hu'
  have h₁ := (terminal_star (I.bound k) z).trans ((star_le F.small z.val).trans ha')
  change |(terminal A g m k z.val.val).re| ≤ _ at h₁
  simp only [terminal,terminalSum,hz] at h₁
  exact h₁

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
