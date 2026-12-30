import ConformalPhi4.WardProbeTerminal
import ConformalPhi4.WardMobileBill

/-! The separated term at one integration. Read both entries in
the zero-field norm after removing their scalar product. -/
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

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)

include G in
lemma Context.free_star (k : ℕ) (v : A.RealV) :
    Anchored.starNorm (F.freeR k v).val ≤ 2*C*A.combined v.val := by
  have h := (EndPoint.free_spare F.critical F.small G.cp G.step (F.step k) v.val).2
  have hc := G.cp
  have hv' := combined_nn v.val
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2*C*A.combined v.val)).mp
  change ENNReal.ofReal (Anchored.starNorm (A.move (parent_origin P) ((F.step k).free v.val))) ≤ _
  rw [(move_size _ _).2.1,Anchored.star_eq,ENNReal.ofReal_mul (by positivity)]
  exact (polymerNorm_weight_mono (by norm_num : (0:ℝ) ≤ 1)
    (fun X => zeroFieldNorm A.S.rg.t (((F.step k).free v.val).val X))).trans
    ((le_max_left _ _).trans h)

include G in
lemma Context.endpoint_star (hy : y.lev = 0) (k : ℕ) (hg : d = 0 ∨ BlockGap {y} {Δ₀} d)
    (u : RealAt A y) (v : A.RealV) :
    |mobilePair A g m k 0 j u.val.val v.val.val - readReal g m k u * readReal g m k v| ≤
      4 * (2:ℝ)^(-d/2) * Anchored.starNorm u.val * Anchored.starNorm v.val := by
  have h := EndPoint.connected F.critical G.endSmall G.links.limits hy rfl k hg u.val v.val
  rw [← read_cast F.critical G.links.limits k u,← read_cast F.critical G.links.limits k v] at h
  have h' := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re,mul_comm (readReal g m k v)] at h'
  rw [mobilePair,pairRead,endpointPair_eq]
  exact h'

include G hw hp ht hv ha in
theorem Context.separate_star (k : ℕ) (v : A.RealV) (hx : y ∈ X)
    (hg : d = 0 ∨ BlockGap {parentMark P.L y} {Δ₀} d)
    (hb : U.charge A w ≤ ENNReal.ofReal a) :
    let u := shellImage A g m k j (values w)
    let z := shellImage A g m k 0 v.val.val
    |mobilePair A g m (k+1) 0 (nextSource P.L (scalingDimension ε) j) u z -
      finalValue A g m k 1 j (values w) * finalValue A g m k 1 0 v.val.val| ≤
      4 * (2:ℝ)^(-d/2) * (stepPrice U T * a) * (2*C*A.combined v.val) := by
  let t := Volume.large A 0 0 (2*P.κ) (values w)
  have h₀ : t ≤ ENNReal.ofReal t.toReal := (ENNReal.ofReal_toReal hw.2.2.1).symm.le
  obtain ⟨u,hu,_⟩ := G.advance_at hp ht hw hv ENNReal.toReal_nonneg h₀ k (next_mem P.L hx)
  have hs : Anchored.starNorm u.val ≤ stepPrice U T * a := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (step_pos U T).le ha)).mp
    rw [Anchored.star_eq,hu,ENNReal.ofReal_mul (step_pos U T).le]
    exact (G.star_step hw hp ht k).trans (mul_le_mul_of_nonneg_left hb zero_le)
  have hq := G.endpoint_star (j := nextSource P.L (scalingDimension ε) j) rfl (k+1) hg u (F.freeR k v)
  have hV : (F.freeR k v).val.val = shellImage A g m k 0 v.val.val := F.free_formula k v
  intro w' z
  rw [finalValue_step,finalValue_step]
  simp only [readReal,hu,hV] at hq
  exact hq.trans (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
    (G.free_star k v) (apply_nonneg _ _) (mul_nonneg (by positivity)
      (mul_nonneg (step_pos U T).le ha)))

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
