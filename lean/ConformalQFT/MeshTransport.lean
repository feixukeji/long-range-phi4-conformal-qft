import ConformalQFT.MeshControl
import ConformalQFT.MeshShrink
import ConformalPhi4.BMS.QuadraticScale

/-! Pair supports under blocking. An old kernel vanishes on every
disconnected fine pair, even when both sites have the same parent. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation
open private up_index from ConformalQFT.MeshChildren
open private value_shrink from ConformalQFT.MeshShrink
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {H L σ : ℕ} {hσ : 2 ≤ σ} {Z X : Finset Blk}

lemma parent_site (ho : Odd L) (hH : Odd H) (i : ℕ) (z : Site) :
    up (L := L) (siteBlock H i z) = siteBlock (H*L) (i+1) z := by
  refine Blk.ext rfl ?_
  rw [up_index]
  exact (blockIndex_mul ho hH z).symm

lemma pair_partition (ho : Odd L) (hH : Odd H) (hz : IsPoly L 1 Z) (f : Site × Site → ℂ) :
    (∑ X ∈ Quad.index L Z, ∑ z ∈ pairs H 0 X, f z) = ∑ z ∈ pairs (H*L) 1 Z, f z := by
  have he (z : Site × Site) : (pairSupport H 0 z).image (up (L := L)) =
      pairSupport (H*L) 1 z := by
    rw [pairSupport,Finset.image_insert,Finset.image_singleton,parent_site ho hH,parent_site ho hH]
    rfl
  have hu : (Quad.index L Z).biUnion (pairs H 0) = pairs (H*L) 1 Z := by
    ext z
    simp only [Finset.mem_biUnion,Quad.mem_index ho hz,pairs_mem hH,pairs_mem (hH.mul ho)]
    exact ⟨fun ⟨X,h,e⟩ => (he z).symm.trans (e ▸ h : (pairSupport H 0 z).image
      (up (L := L)) = Z),fun h => ⟨_,(he z).trans h,rfl⟩⟩
  rw [← hu,Finset.sum_biUnion]
  intro X _ Y _ hne
  exact Finset.disjoint_left.mpr fun z hx hy => hne
    (((pairs_mem hH z).mp hx).symm.trans ((pairs_mem hH z).mp hy))

lemma pair_scaling (ho : Odd L) (d : ℝ) (g : ℂ) (C : Site → ℝ) (w : Kernels)
    (z : Site) (u v : ℝ) :
    (L:ℂ)^6 * (g^2 * wickPair w (fun a => (L:ℝ)^(-(2*d))*C a) z
      ((L:ℝ)^(-d)*u) ((L:ℝ)^(-d)*v)) =
      ((↑((L:ℝ)^(3-4*d):ℝ):ℂ)*g)^2 * wickPair (transferKernel L d w) C z u v := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  let t := (L:ℝ)^(-d)
  have ht : 0 < t := Real.rpow_pos_of_pos hl _
  have h₂ : (L:ℝ)^(-(2*d)) = t^2 := by
    unfold t; rw [← Real.rpow_mul_natCast hl.le]; congr 1; push_cast; ring
  have h₄ : (L:ℝ)^(3-4*d) = (L:ℝ)^3 * t^4 := by
    unfold t
    rw [← Real.rpow_mul_natCast hl.le,← Real.rpow_ofNat (L:ℝ) 3,← Real.rpow_add hl]
    congr 1; push_cast; ring
  have h (p : Fin 3) : transferKernel L d w p z = ((t:ℂ)^(2*(p.val+1)))⁻¹ * w p z := by
    have he : (L:ℝ)^(2*((p.val:ℝ)+1)*d) = (t^(2*(p.val+1)))⁻¹ := by
      unfold t
      rw [← Real.rpow_mul_natCast hl.le,← Real.rpow_neg hl.le]
      congr 1; push_cast; ring
    rw [transferKernel,he,Complex.ofReal_inv,Complex.ofReal_pow]
  obtain ⟨h₃,h₂',h₁⟩ := Quad.hom t u v (C 0) (C z)
  rw [show (L:ℝ)^(-d) = t from rfl]
  simp only [wickPair,h₂,h₄,h,h₃,h₂',h₁,Fin.val_zero,Fin.val_one,show (2:Fin 3).val = 2 from rfl]
  push_cast
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp

lemma fine_pair_formula (ho : Odd L) (hH : Odd H) (hx : ∀ x ∈ X, x.lev = 0)
    (g : ℂ) (C : Site → ℝ) {w : Kernels} {A : ℝ} (hw : KernelBound H A w)
    (φ : BMS.Field σ hσ X) :
    meshQ H L 0 g C w φ = g^2 * (∑ z ∈ pairs H 0 X, pairValue H w C φ z) / (H:ℂ)^6 := by
  unfold meshQ
  split
  · rfl
  rename_i hp
  have hz : ∑ z ∈ pairs H 0 X, pairValue H w C φ z = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    have hd : 1 ≤ ‖point H (z.1-z.2)‖ := by
      rw [point_sub]
      exact le_of_not_gt fun h => hp (Quad.touch ho.pos hx (pair_in_tX hH hz) h)
    simp [pairValue,wickPair,fun p => (hw p _).1 hd]
  rw [hz,mul_zero,zero_div]

theorem meshQ_transfer (ho : Odd L) (hH : Odd H) (hz : IsPoly L 1 Z) (d : ℝ) (g : ℂ)
    (C : Site → ℝ) {w : Kernels} {A : ℝ} (hw : KernelBound H A w)
    (φ : BMS.Field σ hσ Z) :
    (∑ X ∈ Quad.index L Z,
       if hu : ∀ x ∈ X, up (L := L) x ∈ Z then
         meshQ H L 0 g (fun z => (L:ℝ)^(-(2*d))*C z) w (shrinkField ho d hu φ) else 0) =
    meshQ (H*L) L 1 ((↑((L:ℝ)^(3-4*d):ℝ):ℂ)*g) C (transferKernel L d w) φ := by
  have hl : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
  conv_rhs => rw [meshQ,if_pos hz,← pair_partition ho hH hz,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun X hX => ?_
  have he := (Quad.mem_index ho hz).mp hX
  have hx := Quad.level hz he
  have hu : ∀ x ∈ X, up (L := L) x ∈ Z := fun x hm => he ▸ Finset.mem_image_of_mem _ hm
  rw [dif_pos hu,fine_pair_formula ho hH hx _ _ hw,Nat.cast_mul,mul_pow (H:ℂ) (L:ℂ),mul_comm ((H:ℂ)^6),
    ← div_div]
  congr 1
  rw [eq_div_iff (pow_ne_zero 6 hl),mul_comm _ ((L:ℂ)^6),Finset.mul_sum,Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z h => ?_
  have hmem := Finset.mem_product.mp (Finset.mem_filter.mp h).1
  rw [pairValue,pairValue,readSite,readSite,
    value_shrink ho hH hx hz.2 hu d φ hmem.1,value_shrink ho hH hx hz.2 hu d φ hmem.2]
  exact pair_scaling ho d g C w _ _ _

end
end ConformalQFT.Lattice.Mesh
