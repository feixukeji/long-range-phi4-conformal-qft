import ConformalPhi4.WardBlockFixed

/-! Integer translations rotate the finite site set and preserve both the gas and the shell measure. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp FluctuationLaw
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
local instance (priority := high) rotationEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L] {φ ψ : Sm} {t : Grid}


def rot (a : ℕ) (t : Grid) : Site a ≃ Site a := Equiv.addRight (reduce a t)

omit [NeZero a] in
lemma rot_adj (t : Grid) (i j : Site a) : Adj (rot a t i) (rot a t j) ↔ Adj i j := by
  change Adj (i+reduce a t) (j+reduce a t) ↔ _
  simp only [Adj,Pi.add_apply,add_sub_add_right_eq_sub]

lemma rot_univ (a : ℕ) [NeZero a] (t : Grid) : univ.image (rot a t) = univ :=
  image_univ_of_surjective (rot a t).surjective

lemma rot_reduce (a : ℕ) (t z : Grid) :
    rot a t (reduce a z) = reduce a (z+t) :=
  funext fun _ => (Int.cast_add _ _).symm

lemma rot_residue (a : ℕ) (t : Grid) (y : Blk) :
    rot a t (residue a y) = residue a (translateBlock t y) := rot_reduce _ _ _

attribute [-instance] rotationEq in
lemma rot_project (a : ℕ) (t : Grid) (Y : Finset Blk) :
    (project a Y).image (rot a t) = project a (Y.image (translateBlock t)) := by
  rw [project,project,image_image,image_image]
  exact image_congr fun y _ => rot_residue _ _ _

lemma rot_parent (t : Grid) (i : Site (a*L)) :
    parent a L (rot (a*L) (stretch L t) i) = rot a t (parent a L i) := by
  obtain ⟨z,rfl⟩ : ∃ z, reduce (a*L) z = i := ⟨_,reduce_rep _⟩
  rw [rot_reduce,parent_reduce,parent_reduce,rot_reduce]
  exact congrArg (reduce a) (congrArg Blk.pos (translate_up (NeZero.pos L) t (block 0 z)))

omit [NeZero a] in
lemma rot_filter (t : Grid) (s : Finset (Finset (Site a))) (i : Site a) :
    (s.image (image (rot a t))).filter (fun X => rot a t i ∈ X) =
      (s.filter (fun X => i ∈ X)).image (image (rot a t)) := by
  rw [filter_image]
  exact congrArg _ (filter_congr fun X _ => by simp)

omit [NeZero a] in
lemma rot_sub (t : Grid) (X Y : Finset (Site a)) :
    X.image (rot a t) ⊆ Y.image (rot a t) ↔ X ⊆ Y :=
  image_subset_image_iff (rot a t).injective

lemma rot_pow (a : ℕ) [NeZero a] (t : Grid) :
    univ.powerset.image (image (rot a t)) = univ.powerset := by
  rw [← powerset_image,rot_univ]

lemma rot_small (a : ℕ) [NeZero a] (t : Grid) :
    (small a).image (image (rot a t)) = small a := by
  unfold small
  conv_rhs => rw [← rot_pow a t,filter_image]
  refine congrArg _ (filter_congr fun X _ => ?_)
  rw [card_image_of_injective _ (rot a t).injective]
  exact and_congr (Reindex.conn (rot a t).injective (fun x _ y _ => rot_adj t x y)).symm Iff.rfl

lemma gas_rot (t : Grid) {K K' : Pol a ℂ} {v v' : Site a → ℂ}
    (hv : ∀ i, v' (rot a t i) = v i) (hk : ∀ Y, K' (Y.image (rot a t)) = K Y) :
    Z v' K' = Z v K := by
  have hi := (rot a t).injective
  have he := fams_image (Λ := univ) hi (fun x _ y _ => rot_adj t x y)
  erw [rot_univ] at he
  unfold Z gasOn
  conv_lhs => erw [he,sum_image (image_injective (image_injective hi)).injOn]
  refine sum_congr rfl fun C _ => ?_
  erw [Reindex.union_image,show univ \ (U C).image (rot a t) = (univ \ U C).image (rot a t)
    by rw [image_sdiff _ _ hi,rot_univ],prod_image hi.injOn,prod_image (image_injective hi).injOn]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i _ => hv i) (prod_congr rfl fun Y _ => hk Y)

lemma shift_per {a : ℝ} (hp : φ ∈ periodicSet a) (u : E3) :
    shiftSmooth u φ ∈ periodicSet a := by
  intro x z
  have h := hp (x - euclid u) z
  rw [sub_add_eq_add_sub] at h
  exact h

lemma shift_smooth_meas (u : E3) : Measurable (shiftSmooth u) := by
  have h : shiftSmooth u = Limit.translate (-u) := by
    funext φ; ext; rw [shiftSmooth_apply,Limit.translate_apply,sub_eq_add_neg]
  exact h.symm ▸ Limit.translate_meas _

def fieldShift (u : E3) : Sm ≃ᵐ Sm where
  toFun := shiftSmooth u
  invFun := shiftSmooth (-u)
  left_inv φ := by ext; simp
  right_inv φ := by ext; simp
  measurable_toFun := shift_smooth_meas _
  measurable_invFun := shift_smooth_meas _

omit [NeZero a] [NeZero L] in
lemma shift_shell {D : DCutoff} {Δ : ℝ} {γ : Measure Sm} (hg : ShellLaw D Δ a L γ)
    (u : E3) (f : Sm → ℂ) : (∫ ζ, f (shiftSmooth u ζ) ∂γ) = ∫ ζ, f ζ ∂γ := by
  have he : ⇑(fieldShift u) = Limit.translate (-u) := by
    funext φ; ext; simp [fieldShift,Limit.translate_apply,sub_eq_add_neg]
  have h : γ.map (fieldShift u) = γ := by rw [he]; exact Limit.gaussian_translate hg _
  exact (integral_map_equiv (fieldShift u) f).symm.trans (by rw [h])

lemma shift_add (u : E3) (φ ψ : Sm) :
    shiftSmooth u (φ+ψ) = shiftSmooth u φ + shiftSmooth u ψ := rfl

omit [NeZero L] in
lemma down_shift (hL : 0 < L) (ε : ℝ) (u : E3) (φ : Sm) :
    down L ε (shiftSmooth u φ) = shiftSmooth ((L:ℝ) • u) (down L ε φ) := by
  have hp : (L:ℝ) ≠ 0 := by positivity
  ext y
  simp only [down,shiftSmooth_apply,scl_apply,smul_sub,inv_smul_smul₀ hp]

lemma shift_stretch (t : Grid) (L : ℕ) : offset (stretch L t) = (L:ℝ) • offset t := by
  ext i; simp [offset,stretch,mul_comm]

end
end ConformalPhi4.Volume
