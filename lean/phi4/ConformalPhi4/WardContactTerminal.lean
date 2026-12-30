import ConformalPhi4.WardSpareFill

/-! In the terminal functional the collected correction agrees with
the restriction to polymers touching the hole. -/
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
variable {B₀ : Finset Blk}
open Extraction
variable {B₀ : Finset Blk}

lemma contact_at (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (B₀ : Finset Blk) (w : Data A)
    (hx : X ⊆ Λ) :
    contact A g m k B₀ w X 0 = mergeAt (Tch P.L) Λ B₀
      (fun l => Complex.exp (-potentialAt A g m k {l} 0)) (fun Y => A.bulkInput g m k Y 0)
      (fun Y => if Apart (Tch P.L) Y B₀ then 0 else w Y 0) X := by
  rw [contact,Fill.join_eq subset_rfl,Fill.join_eq hx]
  apply Fill.join_congr
  · intro l hl
    rw [BMS.Unit.eval,dif_pos (singleton_subset_iff.mpr hl),map_zero]
  · intro Y hy
    rw [BMS.Unit.eval,dif_pos hy,map_zero]
  · intro Y hy
    rw [BMS.Unit.eval,dif_pos hy,map_zero]

def boxRead (A : D.Dynamics P ε) (g m : ℝ) (k r : ℕ) (w : Data A) :=
  ∑ X ∈ (blocks r).powerset, w X 0 * boxRatio A g m k X r 0

lemma box_contact (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (hb : B₀ ⊆ blocks r) (v : A.V y) :
    boxRead A g m k r (contact A g m k B₀ v.val) =
      boxRead A g m k r (mask A y B₀ v).val := by
  let K (X) := A.bulkInput g m k X 0
  let s (l : Blk) := Complex.exp (-potentialAt A g m k {l} 0)
  let w (X) := if Apart (Tch P.L) X B₀ then 0 else v.val X 0
  have h := mergeAt_eq (tch_refl P.odd.pos) (fun _ _ => tch_symm) hb s K w
  simp only [boxRead,boxRatio,map_zero,← mul_div_assoc,← Finset.sum_div,mask_val]
  refine congrArg (· / _) (Eq.trans ?_ h)
  exact sum_congr rfl fun X hx => congrArg (· * _) (contact_at A g m k B₀ v.val (mem_powerset.mp hx))

include H hε hl hy in
theorem boxRead_limit (k : ℕ) (v : A.V y) :
    Tendsto (fun r => boxRead A g m k r v.val) atTop (𝓝 (terminal A g m k v.val)) := by
  let f (r : ℕ) (X : Finset Blk) :=
    if X ⊆ blocks r then v.val X 0 * boxRatio A g m k X r 0 else 0
  have hs := (weight_sum hy v zero_le_two (le_trans (by norm_num) (eight P))).1
  have ht : Tendsto (fun r => ∑' X, f r X) atTop (𝓝 (terminal A g m k v.val)) := by
    unfold terminal terminalSum
    refine tendsto_tsum_of_dominated_convergence hs (fun X => ?_) ?_
    · by_cases hz : v.val X 0 = 0
      · simp [f,hz]
      have hX := (anchored_zero v hz).1.2
      refine ((hl k X hX).const_mul (v.val X 0)).congr' ?_
      filter_upwards [exhaustion hX] with r hr
      exact (if_pos hr).symm
    refine Eventually.of_forall fun r X => ?_
    unfold f
    split
    · rename_i hX
      rw [norm_mul,weightAt,mul_comm]
      exact mul_le_mul_of_nonneg_right (box_bounds H hε k hX).1 (norm_nonneg _)
    · rw [norm_zero]; exact weight_nn zero_le_two v X
  exact ht.congr (fun r => by
    rw [tsum_eq_sum (s := (blocks r).powerset)]
    · exact sum_congr rfl fun X hx => if_pos (mem_powerset.mp hx)
    · exact fun X hx => if_neg (mt mem_powerset.mpr hx))

include H hε hl hx hy in
theorem contact_terminal (k : ℕ) (hb : Level B₀) (v : A.V y) {u : A.V x}
    (hu : u.val = contact A g m k B₀ v.val) :
    terminal A g m k u.val = terminal A g m k (mask A y B₀ v).val := by
  refine tendsto_nhds_unique (boxRead_limit H hε hl hx k u)
    ((boxRead_limit H hε hl hy k (mask A y B₀ v)).congr' ?_)
  filter_upwards [exhaustion hb] with r hr
  rw [hu,box_contact _ _ _ _ hr]

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
