import ConformalPhi4.WardInitialShift
import ConformalPhi4.WardBoxSource

/-! Compact support enters the central block in finitely many steps.
The source and box recurrences are the ones from Volume.Propagate. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Volume EndPoint Classical
set_option maxHeartbeats 1300000
open ConformalPhi4.Lattice BMS.BoxStep
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m R M : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk} {r n : ℕ} {f : Test}
  {j : E3 → ℝ} {L : ℕ} {k : Family A}

abbrev Grid := Fin 3 → ℤ

def nearest (x : R3) : Grid := fun i => ⌊x i + 1/2⌋

lemma nearest_bound (x : R3) (i) : |x i - (nearest x i : ℝ)| ≤ 1/2 := by
  have hu := Int.floor_le (x i + 1/2)
  have hl := Int.lt_floor_add_one (x i + 1/2)
  unfold nearest
  rw [abs_le]
  constructor <;> linarith

def Encloses (B : Finset Blk) (f : Test) : Prop :=
  ∀ x : E3, (∃ y ∈ tsupport f, dist (euclid x) y ≤ 1) → ∃ b ∈ B, x ∈ cube b.pos

def nextRegion (L : ℕ) (B : Finset Blk) := (cover L B).image (blockAtLayer 0)

theorem cover_poly (ho : Odd L) (hb : IsPoly L 0 B) : IsPoly L 1 (cover L B) := by
  refine ⟨Step.conn_image (q := up (L := L)) (fun x y => tch_mono (sub_up ho x) (sub_up ho y)) hb.1,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact congrArg (· + 1) (hb.2 x hx)

theorem located_next (hj : Located B j) (ho : Odd L) (d : ℝ) :
    Located (nextRegion L B) (nextSource L d j) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  refine ⟨nextSource_BC hp d hj.1,fun x hx => ?_⟩
  obtain ⟨b,hb,he⟩ := hj.2 _ (right_ne_zero_of_mul hx)
  refine ⟨_,mem_image_of_mem (blockAtLayer 0) (mem_image_of_mem (up (L := L)) hb),?_⟩
  exact shrink_cube ho b ⟨_,he,inv_smul_smul₀ hp.ne' x⟩

theorem located_zero (B : Finset Blk) : Located B 0 :=
  ⟨⟨measurable_const,⟨0,fun _ => by simp⟩,⟨0,fun _ _ => rfl⟩⟩,fun _ h => (h rfl).elim⟩


def sourceAt (L : ℕ) (Δ : ℝ) (j : E3 → ℝ) (i : ℕ) := (nextSource L Δ)^[i] j
def regionAt (L : ℕ) (B : Finset Blk) (i : ℕ) := (nextRegion L)^[i] B

lemma sourceAt_succ (L : ℕ) (Δ : ℝ) (j : E3 → ℝ) (i : ℕ) :
    sourceAt L Δ j (i+1) = nextSource L Δ (sourceAt L Δ j i) :=
  Function.iterate_succ_apply' ..

lemma regionAt_succ (L : ℕ) (B : Finset Blk) (i : ℕ) :
    regionAt L B (i+1) = nextRegion L (regionAt L B i) := Function.iterate_succ_apply' ..

lemma sourceAt_mass (hL : 1 ≤ L) (Δ : ℝ) (j : E3 → ℝ) (i : ℕ) :
    mass (sourceAt L Δ j i) = ((L:ℝ)^(-Δ))^i * mass j := by
  induction i with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ i ih =>
    rw [sourceAt_succ,scale_mass (by exact_mod_cast hL : 0 < (L:ℝ)),ih,pow_succ',mul_assoc]

theorem located_iterate (h : Located B j) (ho : Odd L) (Δ : ℝ) (i : ℕ) :
    Located (regionAt L B i) (sourceAt L Δ j i) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [regionAt_succ,sourceAt_succ]; exact located_next ih ho Δ

def propagate (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (w : Data A) :
    ℕ → Data A
  | 0 => w
  | i+1 => relabelRemainder P.L 0 1
      (oneMark A g m (n+i) (sourceAt P.L (scalingDimension ε) j i) (propagate A g m n j w i))


lemma mem_blocks {x : Grid} : Blk.mk 0 x ∈ blocks r ↔ ∀ i, |x i| ≤ (r:ℤ) := by
  simp [blocks,mem_box]

lemma blocks_layer (r : ℕ) : Level (blocks r) := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  rfl

theorem blocks_poly (hl : 1 ≤ L) (r : ℕ) : IsPoly L 0 (blocks r) := by
  have h0 : Blk.mk 0 0 ∈ blocks r := mem_blocks.mpr fun i => by simp
  refine ⟨⟨⟨_,h0⟩,?_⟩,blocks_layer r⟩
  intro S hs hn hc
  have path (n : ℕ) (hnr : n ≤ r) (x : Grid) (hx : ∀ i, |x i| ≤ (n:ℤ)) :
      Blk.mk 0 x ∈ S ↔ Blk.mk 0 0 ∈ S := by
    induction n generalizing x with
    | zero =>
      have : x = 0 := funext fun i => abs_nonpos_iff.mp (by simpa using hx i)
      rw [this]
    | succ n ih =>
      let y : Grid := fun i => max (-(n:ℤ)) (min (n:ℤ) (x i))
      have hy (i) : |y i| ≤ (n:ℤ) := by unfold y; rw [abs_le]; omega
      have he : Tch L (Blk.mk 0 x) (Blk.mk 0 y) :=
        (tch_same hl 0 x y).mpr fun i => by have := abs_le.mp (hx i); unfold y; rw [abs_le]; omega
      have hx' : Blk.mk 0 x ∈ blocks r := mem_blocks.mpr fun i => by have := hx i; omega
      have hy' : Blk.mk 0 y ∈ blocks r := mem_blocks.mpr fun i => by have := hy i; omega
      rw [← ih (by omega) y hy]
      exact ⟨fun h => by_contra fun h' => hc _ h _ hy' h' he,
        fun h => by_contra fun h' => hc _ h _ hx' h' (tch_symm he)⟩
  obtain ⟨x,hx⟩ := hn
  have hcenter : Blk.mk 0 0 ∈ S := by
    have ht := hs hx
    obtain ⟨x,h,rfl⟩ := mem_image.mp ht
    exact (path r le_rfl _ (mem_blocks.mp (hs hx))).mp hx
  refine Subset.antisymm hs ?_
  intro y hy
  obtain ⟨z,h,rfl⟩ := mem_image.mp hy
  exact (path r le_rfl z (mem_blocks.mp (mem_image_of_mem _ h))).mpr hcenter

lemma encloses_blocks (hR : R+2 ≤ (r:ℝ)) (hf : tsupport f ⊆ Metric.closedBall 0 R) :
    Encloses (blocks r) f := by
  rintro x ⟨y,hy,he⟩
  let z := euclid x
  have hz : ‖z‖ ≤ 1+R := by
    rw [← dist_zero_right]
    exact (dist_triangle z y 0).trans (add_le_add he (Metric.mem_closedBall.mp (hf hy)))
  refine ⟨Blk.mk 0 (nearest z),mem_blocks.mpr fun i => ?_,
    mem_cube.mpr fun i => nearest_bound z i⟩
  have hi : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
  have h : |(nearest z i : ℝ)| ≤ r := by
    rw [abs_le]
    have ha := abs_le.mp hi
    have hb := abs_le.mp (nearest_bound z i)
    constructor <;> linarith
  exact_mod_cast h

theorem common_region (hl : 1 ≤ L) {S : Set R3} (hS : IsCompact S) :
    ∃ r : ℕ, IsPoly L 0 (blocks r) ∧ ∀ f : Test, tsupport f ⊆ S → Encloses (blocks r) f := by
  obtain ⟨R,hR⟩ := hS.isBounded.subset_closedBall (0:R3)
  obtain ⟨r,hr⟩ := exists_nat_gt (R+2)
  exact ⟨r,blocks_poly hl r,fun _ hf => encloses_blocks hr.le (hf.trans hR)⟩

lemma Encloses.located {B : Finset Blk} (h : Encloses B f) (hf : HasCompactSupport f) :
    Located B (f ∘ euclid) :=
  ⟨Ward1.BC.ofCont (sm_cont (raw f)) (raw_compact hf),
    fun x hx => h x ⟨euclid x,subset_tsupport f hx,by simp⟩⟩

lemma next_blocks (ho : Odd L) (hl : 3 ≤ L) (r : ℕ) :
    nextRegion L (blocks r) ⊆ blocks (r-1) := by
  intro z hz
  obtain ⟨_,hz₁,rfl⟩ := mem_image.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz₁
  obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hx
  change Blk.mk 0 (par L x) ∈ blocks (r-1)
  refine mem_blocks.mpr fun i => ?_
  have hi : |x i| ≤ (r:ℤ) := by simpa using mem_box.mp hx₁ i
  have hb : 2 * |x i - (L:ℤ) * par L x i| ≤ L-1 := par_bound ho (x i)
  have hL : (3:ℤ) ≤ L := by exact_mod_cast hl
  have hu := abs_sub_le (0:ℤ) (x i) ((L:ℤ) * par L x i)
  rw [zero_sub,abs_neg,abs_mul,abs_of_pos (by omega : (0:ℤ) < L),zero_sub,abs_neg] at hu
  by_contra h
  have hp : 1 ≤ |par L x i| := by omega
  have hr : (r:ℤ) ≤ |par L x i| := by omega
  nlinarith

theorem region_small (ho : Odd L) (hl : 3 ≤ L) (r : ℕ) (i : ℕ) :
    regionAt L (blocks r) i ⊆ blocks (r-i) ∧
    (r ≤ i → (cover L (regionAt L (blocks r) i)).card ≤ 1) := by
  have h : regionAt L (blocks r) i ⊆ blocks (r-i) := by
    induction i with
    | zero => exact subset_rfl
    | succ i ih =>
      rw [regionAt_succ,← Nat.sub_sub]
      exact (image_mono (blockAtLayer 0) (image_mono (up (L := L)) ih)).trans (next_blocks ho hl _)
  refine ⟨h,fun hi => card_image_le.trans ((card_le_card h).trans ?_)⟩
  rw [Nat.sub_eq_zero_of_le hi]
  exact card_image_le.trans (by simp [card_box])

lemma dim_lower (A : D.Dynamics P ε) : 1 ≤ 2 * scalingDimension ε := by
  unfold scalingDimension
  linarith [A.S.small.range.2]

lemma dim_upper (A : D.Dynamics P ε) : 2 * scalingDimension ε ≤ 3/2 := by
  unfold scalingDimension
  linarith [A.S.small.range.1]



end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
