import ConformalPhi4.Limit.FarPower

/-! 平移后的公共插入盒。固定裸距离 Z 内的两点可用与位置无关的块数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Polymer Classical
open ConformalPhi4.Lattice
variable {L M r : ℕ} {Z : ℝ} {x y : E3}

def siteOf (x : E3) := Volume.block 0 (nearest (euclid x))
def nearBox (x : E3) (r : ℕ) := (box (nearest (euclid x)) r).image (Volume.block 0)

lemma nearBox_card (x : E3) (r : ℕ) : (nearBox x r).card = (2*r+1)^3 := by
  unfold nearBox
  rw [card_image_of_injective _ (fun _ _ h => congrArg Blk.pos h),card_box]

lemma nearBox_site (hr : Z+1 ≤ r) (h : ‖x-y‖ ≤ Z) : siteOf y ∈ nearBox x r := by
  refine mem_image_of_mem _ (mem_box.mpr fun i => ?_)
  have h₁ : |x i - nearest (euclid x) i| ≤ 1/2 := nearest_bound _ _
  have h₂ : |y i - nearest (euclid y) i| ≤ 1/2 := nearest_bound _ _
  have h₃ : |x i-y i| ≤ Z := (norm_le_pi_norm (x-y) i).trans h
  have ht : |(nearest (euclid y) i:ℝ) - nearest (euclid x) i| ≤ r := by
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith
  exact_mod_cast ht

lemma siteOf_cube (x : E3) : x ∈ cube (siteOf x).pos := mem_cube.mpr (nearest_bound (euclid x))

lemma nearBox_poly (hl : 1 ≤ L) (x : E3) (r : ℕ) : IsPoly L 0 (nearBox x r) := by
  let f := fun u : Blk => Volume.block 0 (u.pos + nearest (euclid x))
  have he : nearBox x r = (blocks r).image f := by
    ext b
    constructor
    · intro hb
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      refine mem_image.mpr ⟨Volume.block 0 (z-nearest (euclid x)),mem_blocks.mpr (mem_box.mp hz),?_⟩
      simp [f,Volume.block]
    intro hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    refine mem_image_of_mem _ (mem_box.mpr fun i => ?_)
    simpa [Volume.block] using mem_box.mp hz i
  rw [he]
  have ht (u) (hu : u ∈ blocks r) (v) (hv : v ∈ blocks r) (h : Tch L u v) :
      Tch L (f u) (f v) := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hv
    refine (tch_same hl 0 _ _).mpr fun i => ?_
    simpa [Volume.block,add_sub_add_right_eq_sub] using (tch_same hl 0 u v).mp h i
  have h := (blocks_poly hl r).1
  refine ⟨⟨h.1.image _,fun S hS hn hc => ?_⟩,fun b hb => ?_⟩
  · obtain ⟨b,hb⟩ := hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (hS hb)
    have h' := h.2 ((blocks r).filter fun t => f t ∈ S) (filter_subset _ _)
      ⟨u,mem_filter.mpr ⟨hu,hb⟩⟩ (fun a ha b hb' hnb hab =>
        hc _ (mem_filter.mp ha).2 _ (mem_image_of_mem f hb') (fun h => hnb (mem_filter.mpr ⟨hb',h⟩))
          (ht a (mem_filter.mp ha).1 b hb' hab))
    refine Subset.antisymm hS ?_
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    rw [← h'] at ht
    exact (mem_filter.mp ht).2
  obtain ⟨_,_,rfl⟩ := mem_image.mp hb
  rfl

def spanCost (L M : ℕ) : ℝ := (3*L:ℝ)^M
def spatialRate (L M : ℕ) : ℝ := (4 * spanCost L M)⁻¹
def separation (L M : ℕ) (x : E3) := ‖x‖ / (2 * spanCost L M)
def reachBound (L M r t : ℕ) : ℝ := 2*(r+2+(t:ℝ)) + 2*spanCost L M

lemma spanCost_one (hL : 1 ≤ L) (M : ℕ) : 1 ≤ spanCost L M := by
  have : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  exact one_le_pow₀ (by linarith)

lemma rate_pos (hL : 1 ≤ L) (M : ℕ) : 0 < spatialRate L M := by
  have := spanCost_one hL M
  unfold spatialRate; positivity

lemma weight_rate (hL : 1 ≤ L) (M : ℕ) (x : E3) :
    (2:ℝ)^(-separation L M x/2) = spaceWeight (spatialRate L M • x) := by
  rw [spaceWeight,norm_smul,Real.norm_of_nonneg (rate_pos hL _).le,separation,spatialRate]
  congr 1; ring

theorem distant_box (hL : 1 ≤ L) {t : ℕ} (hx : reachBound L M r t ≤ ‖x‖) :
    1 ≤ separation L M x ∧ Apart (Tch L) (nearBox x t) (blocks r) ∧
      BlockGap (blocks r) {siteOf x} ((3*L:ℝ)^M * separation L M x) := by
  have hp := zero_lt_one.trans_le (spanCost_one hL M)
  unfold reachBound at hx
  refine ⟨(le_div_iff₀ (by positivity : 0 < 2 * spanCost L M)).mpr ?_,?_,
    gap_weaken (distant_block r x) ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) t]
  · intro u hu v hv ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have hh : ‖x‖ ≤ r+2+(t:ℝ) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r+2+(t:ℝ))).mpr fun i => ?_
      have h₁ : |x i - nearest (euclid x) i| ≤ 1/2 := nearest_bound _ _
      have h₂ : |(z i:ℝ) - nearest (euclid x) i| ≤ t := by exact_mod_cast mem_box.mp hz i
      have h₃ : |(w i:ℝ)| ≤ r := by exact_mod_cast mem_blocks.mp (mem_image_of_mem _ hw) i
      have h₄ : |(z i:ℝ)-w i| ≤ 1 := by exact_mod_cast (tch_same hL 0 z w).mp ht i
      rw [Real.norm_eq_abs,abs_le]
      rw [abs_le] at h₁ h₂ h₃ h₄
      constructor <;> linarith
    linarith [norm_nonneg x]
  · change spanCost L M * (‖x‖/(2*spanCost L M)) ≤ _
    rw [show spanCost L M * (‖x‖/(2*spanCost L M)) = ‖x‖/2 by field_simp]
    linarith [Nat.cast_nonneg (α := ℝ) t]

end
end ConformalPhi4.Limit
