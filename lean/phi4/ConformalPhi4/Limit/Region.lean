import ConformalPhi4.Limit.Shift

/-! 公共支集的零层锚区及其有限步收缩。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical ConformalPhi4.Lattice

variable {L r : ℕ} {R : ℝ} {f : Test}

lemma mem_blocks {x : Volume.Grid} : Volume.block 0 x ∈ blocks r ↔ ∀ i, |x i| ≤ (r:ℤ) := by
  simp [blocks,Volume.block,mem_box]

lemma blocks_layer (r : ℕ) : Layer (blocks r) := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  rfl

theorem blocks_poly (hl : 1 ≤ L) (r : ℕ) : IsPoly L 0 (blocks r) := by
  have h0 : Volume.block 0 0 ∈ blocks r := mem_blocks.mpr fun i => by simp
  refine ⟨⟨⟨_,h0⟩,?_⟩,blocks_layer r⟩
  intro S hs hn hc
  have path (n : ℕ) (hnr : n ≤ r) (x : Volume.Grid) (hx : ∀ i, |x i| ≤ (n:ℤ)) :
      Volume.block 0 x ∈ S ↔ Volume.block 0 0 ∈ S := by
    induction n generalizing x with
    | zero =>
      have : x = 0 := funext fun i => abs_nonpos_iff.mp (by simpa using hx i)
      rw [this]
    | succ n ih =>
      let y : Volume.Grid := fun i => max (-(n:ℤ)) (min (n:ℤ) (x i))
      have hy (i) : |y i| ≤ (n:ℤ) := by unfold y; rw [abs_le]; omega
      have he : Tch L (Volume.block 0 x) (Volume.block 0 y) :=
        (tch_same hl 0 x y).mpr fun i => by have := abs_le.mp (hx i); unfold y; rw [abs_le]; omega
      have hx' : Volume.block 0 x ∈ blocks r := mem_blocks.mpr fun i => by have := hx i; omega
      have hy' : Volume.block 0 y ∈ blocks r := mem_blocks.mpr fun i => by have := hy i; omega
      rw [← ih (by omega) y hy]
      exact ⟨fun h => by_contra fun h' => hc _ h _ hy' h' he,
        fun h => by_contra fun h' => hc _ h _ hx' h' (tch_symm he)⟩
  obtain ⟨x,hx⟩ := hn
  have hcenter : Volume.block 0 0 ∈ S := by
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
  refine ⟨Volume.block 0 (nearest z),mem_blocks.mpr fun i => ?_,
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
  change Volume.block 0 (par L x) ∈ blocks (r-1)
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

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε g μ : ℝ} {A : D.Dynamics P ε}

lemma dim_lower (A : D.Dynamics P ε) : 1 ≤ 2 * scalingDimension ε := by
  unfold scalingDimension
  linarith [A.S.small.range.2]

lemma dim_upper (A : D.Dynamics P ε) : 2 * scalingDimension ε ≤ 3/2 := by
  unfold scalingDimension
  linarith [A.S.small.range.1]

def laplace (A : D.Dynamics P ε) (g μ : ℝ) (n m : ℕ) (r : ℕ) (f : Test) :=
  transform A g μ n m (blocks r) f (H D (dim_lower A) P.L1.le n f)

theorem fixed_laplace (h : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    (n m : ℕ) (hf : HasCompactSupport f) (hr : Encloses (blocks r) f)
    {ν : ℕ → Measure (ConformalPhi4.Field R3)}
    (hν : ∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (ν q)) :
    Tendsto (fun q => ∫ φ, Real.exp (φ f) ∂ν q) atTop (𝓝 (laplace A g μ n m r f)) :=
  h A g μ hg hc n m f hf _ (blocks_poly P.odd.pos r) hr _
    (H_shift D (dim_lower A) P.L1.le n f) ν hν

theorem fixed_exists (h : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    (n m : ℕ) (hf : HasCompactSupport f) {ν : ℕ → Measure (ConformalPhi4.Field R3)}
    (hν : ∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (ν q)) :
    ∃ z, Tendsto (fun q => ∫ φ, Real.exp (φ f) ∂ν q) atTop (𝓝 z) := by
  obtain ⟨r,_,hr⟩ := common_region P.odd.pos hf
  exact ⟨_,fixed_laplace h hc hg n m hf (hr f (Set.Subset.refl _)) hν⟩

end
end ConformalPhi4.Limit
