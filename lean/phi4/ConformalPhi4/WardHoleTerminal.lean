import ConformalPhi4.WardHoleBilinear

/-! Terminal unit and connected identities, with arbitrary anchored
inputs on layer zero of any autonomous scale. -/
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
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable (hε : Small P ε) (hl : Limits A g m)
variable (hx : x.lev = 0) (hy : y.lev = 0)

include H hε hl in
lemma bound (k : ℕ) : EndBound (hole A g m k) := fun _ h => (hole_bounds H hε hl k h).1

include H hε hl hx hy in
theorem unit_merge (k : ℕ) {B₀ : Finset Blk} (hb : Level B₀) {u : A.V x}
    (hu : u.val = unitMark A g m k B₀) (v : A.V y) :
    separate A g m k u v =
      terminal A g m k v.val - terminal A g m k (mask A y B₀ v).val := by
  have hs := bound H hε hl k
  unfold separate terminal terminalSum
  rw [← (terminal_absolute hs hy v).1.tsum_sub (terminal_absolute hs hy (mask A y B₀ v)).1]
  refine tsum_congr fun Y => ?_
  rw [mask_val]
  by_cases hv : v.val Y 0 = 0
  · simp [hv]
  rw [sectionValue,unit_point H hε hl k hb hx hu (anchored_zero v hv).1.2]
  split <;> simp

lemma pair_touch (g m : ℝ) (k : ℕ) (ht : Tch P.L x y) (u : A.V x) (v : A.V y) :
    separate A g m k u v = 0 := by
  rw [separate_eq]
  refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro Y
  refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro X
  split
  swap
  · rfl
  rename_i hap
  by_cases hu : u.val X 0 = 0
  · rw [hu,mul_zero,zero_mul]
  by_cases hv : v.val Y 0 = 0
  · rw [hv,zero_mul,zero_mul]
  exact False.elim (hap _ (anchored_zero v hv).2 _ (anchored_zero u hu).2 (tch_symm ht))

include H hε hl hx hy in
theorem connected (k : ℕ) (hd : d = 0 ∨ BlockGap {x} {y} d) (u : A.V x) (v : A.V y) :
    ‖separate A g m k u v - terminal A g m k v.val * terminal A g m k u.val‖ ≤
      4 * (2:ℝ)^(-d/2) * Anchored.starNorm u * Anchored.starNorm v := by
  let G := weightAt 8 v
  let z := 4 * (2:ℝ)^(-d/2)
  let w := hole A g m k
  have hz : 0 ≤ z := by unfold z; positivity
  obtain ⟨hF,hf⟩ := weight_sum hx u (by norm_num) (eight P)
  obtain ⟨hG,hg⟩ := weight_sum hy v (by norm_num) (eight P)
  have hs := bound H hε hl k
  have hu := (terminal_absolute hs hx u).1
  have hv := (terminal_absolute hs hy v).1
  have h (Y) :
      ‖v.val Y 0 * sectionValue A g m k u Y - v.val Y 0 * w Y * terminal A g m k u.val‖ ≤
        z * Anchored.starNorm u * G Y := by
    by_cases hY : v.val Y 0 = 0
    · simp [hY,G,weightAt]
    obtain ⟨hp,hm⟩ := anchored_zero v hY
    have hh := (section_absolute H hε hl hx k u hp.2).1
    rw [sectionValue,terminal,terminalSum,← tsum_mul_left,← tsum_mul_left,
      ← (hh.mul_left (v.val Y 0)).tsum_sub (hu.mul_left (v.val Y 0 * w Y))]
    have ha := (hF.mul_left z).mul_right (G Y)
    have hb := (hh.mul_left (v.val Y 0)).sub (hu.mul_left (v.val Y 0 * w Y))
    refine (norm_tsum_le_tsum_norm hb.norm).trans ((hb.norm.tsum_le_tsum (fun X => ?_) ha).trans ?_)
    · by_cases hX : u.val X 0 = 0
      · simp [hX,weightAt]
      obtain ⟨hq,hn⟩ := anchored_zero u hX
      have hc := connected_weight H hε hl k hq hp hn hm hd
      change ‖v.val Y 0 * (u.val X 0 * separatedWeight A g m k Y X) -
        v.val Y 0 * w Y * (u.val X 0 * w X)‖ ≤ _
      rw [show v.val Y 0 * (u.val X 0 * separatedWeight A g m k Y X) -
          v.val Y 0 * w Y * (u.val X 0 * w X) =
          (v.val Y 0 * u.val X 0) * (separatedWeight A g m k Y X - w Y * w X) by ring,
        norm_mul,norm_mul]
      exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by unfold z G weightAt; ring)
    · rw [tsum_mul_right,tsum_mul_left]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hz)
        (weight_nn (by norm_num) v Y)
  have h₁ := (separate_absolute H hε hl hx hy k u v).1
  have h₂ := hv.mul_right (terminal A g m k u.val)
  change ‖(∑' Y, v.val Y 0 * sectionValue A g m k u Y) -
    (∑' Y, v.val Y 0 * w Y) * terminal A g m k u.val‖ ≤ _
  rw [← tsum_mul_right,← h₁.tsum_sub h₂]
  have hn := (h₁.sub h₂).norm
  refine (norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum h (hG.mul_left (z * Anchored.starNorm u))).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hg (mul_nonneg hz (apply_nonneg _ _))

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
