import ConformalPhi4.WardEarlyMerge

/-! The finite-prefix collision consumes one total source bound and
one even bound. The two are equal before the first projection. -/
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
variable {z : Family A} {B₁ : Finset Blk} {p : E3 → ℝ} {d b : ℝ}
  (hz : Volume.Input A (2*P.κ) B₁ z) (hz' : RealData (values z))
  (hp : Ward1.BC p) (hp' : mass p ≤ T)
  (hd : d = 0 ∨ BlockGap (cover P.L (regionAt P.L (blocks r) i)) (cover P.L B₁) d)
  (hb' : 0 ≤ b) (hz₁ : Volume.large A 0 0 (2*P.κ) (values z) ≤ ENNReal.ofReal b)

def earlyMergePrice (U : PairPlan P) (T : ℝ) (r : ℕ) :=
  earlyPrice U T (r+2) * U.rate T * reachPrice r

lemma early_pieces_of_joined {t : ℕ} {q z : ℝ} (odd : Bool) (a c e d : ℝ)
    (hs' : 0 ≤ σ) (he : 0 ≤ e) (ha : 0 ≤ a)
    (h₁ : q ≤ a*e)
    (hz : Abstract.Joined K σ ρ₀ (i+1) (t-(i+1)) q q z) :
    Abstract.Pieces K σ ρ₀ i t odd a d c e e z := by
  refine ⟨0,a*e,0,0,a*e,0,by positivity,le_rfl,by positivity,by positivity,
    le_rfl,by positivity,hz.mono ?_ ?_⟩
  · split <;> simpa using h₁
  · simpa only [zero_add,add_zero] using h₁.trans (le_add_of_nonneg_right
      (show 0 ≤ a*e by positivity))

include F I cuts h room hu hs hT hK hj ht hw hr ha hb hz hz' hb' hz₁ in
theorem early_pieces {x : R3} (hx : x.ofLp ∈ cube y.pos)
    (hB : B₁ = {anchorAt P.L y i}) (hi : i < r+1)
    (hk : (P.L:ℝ)^(r+2) ≤ K) (hk' : earlyMergePrice U T r ≤ K)
    (n t : ℕ) (odd : Bool) (c d : ℝ) :
    let p := sourceAt P.L (scalingDimension ε) j i
    let q := merged A g m (n+i) p (values w) (values z)
    Abstract.Pieces K σ ρ₀ i t odd (K*b*Abstract.reach P.L ‖x‖ i) d c a a
      (earlyRead A g m n (i+1) (t-(i+1)) j q) := by
  intro p q
  subst B₁
  have hgap := cover_gap P.odd (by have := P.L180; omega) hx r i
  have hp := (located_iterate hj P.odd (scalingDimension ε) i).1
  obtain ⟨hr',⟨u,he,hu'⟩,hf,_⟩ := F.early_merge hu hw hr ha hb hz hz' hp (mass_le ht A i)
    hgap hb' hz₁ (n+i)
  let l := r+2-(i+1)
  have hl : (i+1)+l = r+2 := by unfold l; omega
  have h₀ : 0 < l := by unfold l; omega
  have hw' : RealData (values u) := by rw [he]; exact hr'
  have ha' := U.rate_pos T
  rw [← he] at hf
  have ht' := F.early_joined I cuts h room hu hs hT hK hj ht hu' hw' (by positivity)
    hf n (t-(i+1)) h₀ (by omega) (by rw [hl]; exact hk)
  rw [he] at ht'
  have hk₀ := zero_le_one.trans ((price_one _ _ _).trans hK)
  have hn : 0 ≤ Abstract.reach P.L ‖x‖ i := by unfold Abstract.reach; positivity
  refine early_pieces_of_joined odd _ c a d (shell_bounds A).1.le ha (by positivity) ?_ ht'
  have hq : 0 ≤ reachPrice r := by unfold reachPrice; positivity
  have hv := reach_bound P.odd.pos r i x (i+1) le_rfl
  have he' : earlyPrice U T l ≤ earlyPrice U T (r+2) :=
    pow_le_pow_right₀ (le_max_left _ _) (by omega)
  calc
    _ ≤ earlyPrice U T (r+2) * (U.rate T * (reachPrice r * Abstract.reach P.L ‖x‖ i) * a * b) := by
      have := earlyPrice_pos U T (r+2)
      gcongr
    _ = earlyMergePrice U T r * b * Abstract.reach P.L ‖x‖ i * a := by unfold earlyMergePrice; ring
    _ ≤ _ := by gcongr

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
