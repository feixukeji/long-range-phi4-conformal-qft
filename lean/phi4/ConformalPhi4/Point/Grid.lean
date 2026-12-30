import ConformalPhi4.Point.ClusterDifference
import ConformalPhi4.Point.Jump
import ConformalPhi4.Point.Close
import ConformalPhi4.Point.Rank

/-! 起始分割的几何性质与实际读数。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}
variable {n : ℕ} {x z : Fin n → R3} {e f : Finset (Fin n)} {i j : Fin n}
  {ν : Limit.Law} (d : Limit.PointCase F U ν)

open FSp EndPoint Dynamics.Frame Polymer Extraction

def tile (x : Fin n → R3) (i : Fin n) := Volume.block 0 (Volume.nearest (x i))
def cubes (x : Fin n → R3) := fun i => (x i).ofLp
def groupsAt (P : Plan N) (x : Fin n → R3) := initialParts P.L (tile x) univ
def material (A : D.Dynamics P ε) (g m : ℝ) (x : Fin n → R3) (e : Finset (Fin n)) :=
  seed A (root (tile x) e) (beginMark A g m (cubes x) (tile x) e)

lemma tile_mem (x : Fin n → R3) (i : Fin n) : cubes x i ∈ cube (tile x i).pos :=
  mem_cube.mpr (Volume.nearest_bound (x i))

lemma tile_zero (P : Plan N) (h : ‖x i‖ < 1/2) : tile x i = Δ₀ :=
  Limit.PointCase.close_anchor P (k := 0) (y := tile x i) rfl (tile_mem x i)
    (by rw [pow_zero]; change 2*‖x i‖ < 1; linarith)

lemma groups_parts (P : Plan N) (x : Fin n → R3) : groupsAt P x ∈ parts univ := initial_parts ..
lemma groups_card (P : Plan N) (x : Fin n → R3) : (groupsAt P x).card ≤ n := by
  simpa [groupsAt,initialParts] using (card_image_le (s := univ) (f := Cluster.comp (meets P.L (tile x)) univ))

omit [NeZero P.L] in
lemma group_poly (he : e ∈ groupsAt P x) : IsPoly P.L 0 (e.image (tile x)) :=
  initial_poly he (fun _ _ => rfl)
lemma group_has (P : Plan N) (x : Fin n → R3) (i : Fin n) :
    ∃ e ∈ groupsAt P x, i ∈ e := by
  have h := mem_univ i
  rw [← covers (groups_parts P x)] at h
  exact mem_biUnion.mp h

def diameterCap (n : ℕ) : ℝ := 8 * (n+1:ℝ)
lemma diameter_big (n : ℕ) : 8 ≤ diameterCap n := by
  unfold diameterCap; linarith [Nat.cast_nonneg (α := ℝ) n]

omit [NeZero P.L] in
lemma cluster_near (hn : 2 ≤ n) (he : e ∈ groupsAt P x) (hl : 1 < e.card) (hi : i ∈ e) :
    neighborDistance hn x i ≤ diameterCap n := by
  obtain ⟨j,hj,hne⟩ := exists_mem_ne hl i
  have hm := cube_estimate (tile_mem x i) (tile_mem x j)
    (polymer_diameter P.odd.pos (group_poly he) (mem_image_of_mem _ hi) (mem_image_of_mem _ hj))
    (by positivity)
  have hs : (e.image (tile x)).card ≤ n :=
    card_image_le.trans (by simpa using card_le_univ e)
  have hs' : ((e.image (tile x)).card:ℝ) ≤ n := by exact_mod_cast hs
  refine (near_le hn x hne).trans (hm.trans ?_)
  unfold diameterCap
  linarith [Nat.cast_nonneg (α := ℝ) n]

omit [NeZero P.L] in
lemma material_single (A : D.Dynamics P ε) (g m : ℝ) (x : Fin n → R3) (i : Fin n) :
    material A g m x {i} = oneSeed A g m (tile x i) (cubes x i) := by
  rw [material,root_single,begin_single]; rfl

omit [NeZero P.L] in
lemma raw_same {b b' : Fin n → Blk} (h : ∀ j ∈ e, b j = b' j) (A : D.Dynamics P ε)
    (g m : ℝ) (hx : ∀ j ∈ e, x j = z j) :
    beginMark A g m (cubes x) b e = beginMark A g m (cubes z) b' e := by
  have hu : e.image b = e.image b' := image_congr h
  have ht (X Y : Finset Blk) (β : e → X) (γ : e → Y) (he : X = Y)
      (hb : ∀ j, (β j).val = (γ j).val) :
      rawBlock A g m X (cubes x) β = rawBlock A g m Y (cubes z) γ := by
    subst Y
    have : β = γ := funext fun j => Subtype.ext (hb j)
    subst γ
    unfold rawBlock
    refine congrArg (pin A X) (congrArg (densityMark A g m X) (funext fun φ =>
      prod_congr rfl fun j _ => ?_))
    rw [cubes,cubes,hx j j.property]
  exact ht _ _ _ _ hu fun j => h j j.property

omit [NeZero P.L] in
lemma material_same (A : D.Dynamics P ε) (g m : ℝ) (h : ∀ j ∈ e, x j = z j) :
    material A g m x e = material A g m z e := by
  have ht (j) (hj : j ∈ e) : tile x j = tile z j := by rw [tile,tile,h j hj]
  have hr : root (tile x) e = root (tile z) e := by
    unfold root; split
    · rename_i he; exact ht _ he.choose_spec
    rfl
  rw [material,material,hr,raw_same ht A g m h]

include d in
theorem read_bare (x : Fin n → R3) (k : ℕ) :
    readMany A g m 0 (k+k) (groupsAt P x) (material A g m x) =
      (bareKernel d.data k x : ℂ) := by
  obtain ⟨p⟩ := start_exists F (b := tile x) (fun _ => rfl) (tile_mem x)
  let v : Finset (Fin n) → Sequence := fun e => seed A (root (tile x) e) (values (p.input e))
  have he (e) (he : e ∈ groupsAt P x) : material A g m x e = v e := by
    unfold v
    rw [p.input_data he]; rfl
  rw [readMany_on _ _ _ _ _ he]
  exact ((p.limit d.toWardCase k k).mono_left alongVolume_le).limUnder_eq

end
end ConformalPhi4.Point
