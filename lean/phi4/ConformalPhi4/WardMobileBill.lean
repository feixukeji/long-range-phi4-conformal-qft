import ConformalPhi4.WardMobileEarly
import ConformalPhi4.WardMobileIdentity

/-! Local correction for the finite prefix. The next point scalar is
removed by collecting at the point anchor. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4700000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hx : y ∈ X)
  (hj : Located X j) (ht : mass j ≤ T)
  {w : Family A} {a t δ : ℝ} (hw : Volume.Input A (2*P.κ) X w)
  (hr : RealData (values w)) (ha : 0 ≤ a)
  (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
  (v : A.RealV) (hv : Anchored.size v.val ≤ t)
  (hd : δ = 0 ∨ BlockGap (cover P.L X) (cover P.L {Δ₀}) δ)
variable (v' : A.RealV) {α : ℝ} (hα : |α| ≤ t)

def mobileDelta (A : D.Dynamics P ε) (g m : ℝ) (k l : ℕ) (j : E3 → ℝ)
    (w : Data A) (v v' : A.RealV) (α : ℝ) :=
  let p := nextSource P.L (scalingDimension ε) j
  let u := shellImage A g m k j w
  mobilePair A g m k (l+1) j w v.val.val -
    (mobilePair A g m (k+1) l p u v'.val.val + α * finalValue A g m (k+1) l p u)

private lemma prefix_arith {x y a t p b : ℝ} (h : x + a*t = p + a*b) :
    x+y-(p+a*b) = y - a*t := by linarith

include G hx hj ht hw hr ha hb hv hd hα in
theorem Context.mobile_bill (k l : ℕ) (he : F.freeR k v = v' + α • F.unitR (k+1)) :
    let p := nextSource P.L (scalingDimension ε) j
    ∃ z : A.RealV, Anchored.size z.val ≤
      collisionPrice U T 1 * (2:ℝ)^(-δ/2) * a * t ∧
      mobileDelta A g m k l j (values w) v v' α = result A g m (k+1) l p z := by
  intro p
  have hx' := next_mem P.L hx
  obtain ⟨w',hw',hW,hsp⟩ := G.advance_at hj ht hw hr ha hb k hx'
  obtain ⟨u,hu,hu'⟩ := G.hit_at hj ht hw hr ha hb v hv hd k
  have hd' : δ = 0 ∨ BlockGap (cover P.L {Δ₀}) (cover P.L {y}) δ := by
    refine hd.imp_right fun h x hx' b hb' => ?_
    obtain ⟨i,hi⟩ := h b ((image_mono (up (L := P.L)) (singleton_subset_iff.mpr hx)) hb') x hx'
    exact ⟨i,by rw [abs_sub_comm]; exact hi⟩
  have hg := gap_move hd' (z := parentMark P.L y) rfl
  obtain ⟨z,hz,hz',_⟩ := collect_spare F.critical (y := parentMark P.L y) rfl
    (Wick.single_poly P.L (show Δ₀.lev = 0 from rfl)) F.small F.units hg w' hsp hsp.even
    (mem_union_left _ (mem_singleton_self Δ₀)) (k+1)
  refine ⟨u - α • z,?_,?_⟩
  · rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,sub_eq_add_neg]
    refine (map_add_le_add Anchored.size _ _).trans ?_
    rw [map_neg_eq_map,map_smul_eq_mul,Real.norm_eq_abs]
    exact (add_le_add hu' (mul_le_mul hα hz' (apply_nonneg _ _)
      ((abs_nonneg _).trans hα))).trans_eq (by unfold collisionPrice; ring)
  have hp : Located (nextRegion P.L X) p := located_next hj P.odd _
  have h := G.mobile_pair_split (next_poly hw.1) hx' hp (next_bound A ht) w' hW α (k+1) l v'
  rw [← he,F.free_formula,hw'] at h
  obtain ⟨R,_,hR,_⟩ := G.mobile_forms (y := Δ₀) rfl hp.1 (next_bound A ht) (k+1) l
  have h₁ : result A g m (k+1) l p (u - α • z) = R u - α * R z := by
    rw [← smul_eq_mul,← map_smul,← map_sub,hR]; rfl
  rw [h₁,hR,hR,hu,hz,hw',mobileDelta,mobilePair_step]
  exact prefix_arith h

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
