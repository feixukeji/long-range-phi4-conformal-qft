import ConformalPhi4.WardPointReach

/-! A translated lattice box enclosing a shifted test with one
unit of space for its initial displacement. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Volume EndPoint Classical
set_option maxHeartbeats 1300000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m R M : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk} {r n : ℕ} {f : Test}
  {j : E3 → ℝ} {L : ℕ} {k : Family A}

open ConformalPhi4.Lattice
variable {x : R3} {y : Blk} {i : ℕ}

open Dynamics
open FSp BMS.Reality

def boxAt (x : R3) (r : ℕ) := (blocks r).image (translateBlock (nearest x))

def baseAt (x : R3) : Blk := ⟨0,nearest x⟩

lemma base_cube (x : R3) : x.ofLp ∈ cube (baseAt x).pos :=
  mem_cube.mpr fun i => nearest_bound x i

lemma boxAt_mem (x : R3) (r : ℕ) {u : Grid} :
    Blk.mk 0 u ∈ boxAt x r ↔ ∀ i, |u i - nearest x i| ≤ (r:ℤ) := by
  constructor
  · intro h
    obtain ⟨v,hv,h⟩ := mem_image.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    have he : z + nearest x = u := congrArg Blk.pos h
    subst u
    intro i
    simpa using (mem_blocks.mp (mem_image_of_mem (Blk.mk 0) hz :
      Blk.mk 0 z ∈ blocks r) i)
  intro h
  exact mem_image.mpr ⟨Blk.mk 0 (u - nearest x),mem_blocks.mpr h,
    by simp [translateBlock]⟩

lemma base_mem (x : R3) (r : ℕ) : baseAt x ∈ boxAt x r :=
  (boxAt_mem x r).mpr fun i => by simp

lemma boxAt_card (x : R3) (r : ℕ) : (boxAt x r).card ≤ (blocks r).card := card_image_le

lemma boxAt_poly (hl : 0 < L) (x : R3) (r : ℕ) : IsPoly L 0 (boxAt x r) := by
  let q := translateBlock (nearest x)
  have hp := blocks_poly hl r
  have ht (a) (ha : a ∈ blocks r) (b) (hb : b ∈ blocks r) (h : Tch L a b) :
      Tch L (q a) (q b) := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    refine (tch_same hl 0 _ _).mpr fun i => ?_
    simpa [q,translateBlock] using (tch_same hl 0 u v).mp h i
  refine ⟨⟨hp.1.1.image q,fun S h₁ h₂ h₃ => ?_⟩,?_⟩
  · have h₄ := hp.1.2 ((blocks r).filter fun u => q u ∈ S) (filter_subset _ _) ?_ ?_
    · refine Subset.antisymm h₁ fun u hu => ?_
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      rw [← h₄] at hv; exact (mem_filter.mp hv).2
    · obtain ⟨u,hu⟩ := h₂
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (h₁ hu)
      exact ⟨v,mem_filter.mpr ⟨hv,hu⟩⟩
    · intro a ha b hb hn hab
      obtain ⟨ha,ha'⟩ := mem_filter.mp ha
      exact h₃ _ ha' _ (mem_image_of_mem q hb) (fun h => hn (mem_filter.mpr ⟨hb,h⟩))
        (ht _ ha _ hb hab)
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  exact hp.2 v hv

def TestAt (x : R3) (R M : ℝ) (f : Test) :=
  tsupport f ⊆ Metric.closedBall x R ∧ 0 ≤ M ∧
  ∀ a ∈ mi 6, ∀ z, |(pa a (raw f) : E3 → ℝ) z| ≤ M

namespace TestAt
variable (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))

include hf in
lemma bounded : BoundedTest (‖x‖ + R) M f := by
  refine ⟨fun z hz => Metric.mem_closedBall.mpr ?_,hf.2⟩
  rw [← dist_zero_right x,add_comm]
  exact (dist_triangle z x 0).trans
    (add_le_add (Metric.mem_closedBall.mp (hf.1 hz)) le_rfl)

lemma member (hr : R+2 ≤ (r:ℝ)) {u : Blk} (hu : u.lev = 0)
    {z : E3} (hz : z ∈ cube u.pos) (hd : dist (euclid z) x ≤ R+1) :
    u ∈ boxAt x r := by
  rw [show u = Blk.mk 0 u.pos from Blk.ext hu rfl]
  refine (boxAt_mem x r).mpr fun i => ?_
  have ha : |z i - x i| ≤ R+1 := by
    rw [dist_eq_norm] at hd
    exact (PiLp.norm_apply_le (euclid z - x) i).trans hd
  have h : |(u.pos i:ℝ) - nearest x i| ≤ r := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ha,abs_le.mp (nearest_bound x i),abs_le.mp (mem_cube.mp hz i)]
  exact_mod_cast h

include hf hr in
lemma encloses : Encloses (boxAt x r) f := by
  rintro z ⟨u,hu,h⟩
  have hb := base_cube (euclid z)
  refine ⟨baseAt (euclid z),member hr rfl hb ?_,hb⟩
  rw [add_comm]
  exact (dist_triangle _ u _).trans (add_le_add h (Metric.mem_closedBall.mp (hf.1 hu)))

end TestAt
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
