import ConformalQFT.BridgeGainLine

/-! Periodicity controls all representatives by the seminorm on the
chosen blocks. Only half the coarse regulator is needed after scaling. -/
namespace ConformalQFT.Lattice.Bridge.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (reg rep reduce reduce_rep children lower upper down Direction)
open Mesh.Quotient.Gain (size size_nn blocks patch scale_C2 reg_patch)
open DCutoff (periodicSet)
noncomputable section
set_option maxHeartbeats 1700000
attribute [local instance high] Bridge.siteEq

variable {a L : ℕ} [NeZero a] {ε κ r : ℝ} {φ : Sm} {X : Finset (Volume.Site a)}

lemma dir_size (X : Finset (Volume.Site a)) (hp : φ ∈ periodicSet a) :
    Direction (size X φ) X φ := by
  refine ⟨hp,fun x hx => ?_⟩
  let i := reduce a x
  let t := x - rep i
  have ht : reduce a t = 0 := by
    rw [show reduce a t = reduce a x - reduce a (rep i) by funext j; exact Int.cast_sub _ _,
      reduce_rep]
    exact sub_self i
  refine C2_le φ (size_nn ..) fun b hb y hy => ?_
  have hy' : y - Volume.offset t ∈ Flow.FC.cube (rep i) := by
    refine mem_cube.mpr fun l => ?_
    change |y l - ((x l - rep i l : ℤ):ℝ) - (rep i l:ℝ)| ≤ _
    rw [Int.cast_sub,sub_sub_eq_add_sub]
    convert mem_cube.mp hy l using 2
    ring
  have h : |(pa b (shiftSmooth (Volume.offset t) φ) : E3 → ℝ) y| ≤ size X φ := by
    rw [pa_shiftSmooth,shiftSmooth_apply]
    let z : blocks X := ⟨upper rep i,mem_image_of_mem _ hx⟩
    let j : ↥(mi 2) := ⟨b,mem_mi.mpr hb⟩
    have hh := trace_le_direction (patch X φ) z j hy'
    rw [patch,trace_restrictSmooth φ z j hy'] at hh
    exact hh
  rwa [Volume.offset_periodic hp ht] at h

variable [NeZero L] {Y : Finset (Volume.Site (a*L))}

lemma downward (ho : Odd L) (hf : Direction r X φ) (hs : Y ⊆ children L X) (ε : ℝ) :
    Direction ((L:ℝ)^(-scalingDimension ε)*r) Y (down L ε φ) := by
  refine ⟨by rw [Nat.cast_mul]; exact Volume.down_periodic ho.pos hf.1 ε,fun x hx => ?_⟩
  have h := Volume.mem_child_chart.mp (hs hx)
  rw [Volume.parent_reduce] at h
  exact (scale_C2 ho ε x φ).trans (mul_le_mul_of_nonneg_left (hf.2 _ h) (by positivity))

lemma reg_down (ho : Odd L) (hk : 0 < κ)
    (hc : 4*(L:ℝ)^(1-2*scalingDimension ε) ≤ 1/2)
    (hp : φ ∈ periodicSet a) (hs : Y ⊆ children L X) :
    reg (4*κ) Y (down L ε φ) ≤ reg (κ/2) X φ := by
  let U := Y.image (lower L rep)
  have hy : ∀ y ∈ U, y.lev = 0 := by
    intro y h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; rfl
  have hz : ∀ z ∈ blocks X, z.lev = 1 := Volume.upper_level _ _
  have hu : ∀ y ∈ U, up (L := L) y ∈ blocks X := by
    intro y h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [Volume.up_lower]
    exact mem_image_of_mem _ (Volume.mem_child_chart.mp (hs hi))
  let v := patch X φ
  have he := (gradientEnergy_shrink ho (by decide : 2 ≤ 6) hu hy hz
    (scalingDimension ε) v).trans
      (mul_le_mul_of_nonneg_left (energy_subset v _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hh : largeReg (4*κ) (shrinkField ho (scalingDimension ε) hu v) ≤ largeReg (κ/2) v := by
    rw [largeReg,largeReg,Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*κ)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hc
      (mul_nonneg hk.le (GaussianSquare.grad_nonneg v))]
  unfold v patch at hh
  rw [shrinkField_restrictSmooth,largeReg_restrictSmooth] at hh
  unfold U at hh
  rw [prod_image (Volume.lower_inj reduce_rep).injOn] at hh
  rw [← reg_patch (κ/2) X φ]
  have hd : down L ε φ ∈ periodicSet (↑(a*L):ℝ) := by
    rw [Nat.cast_mul]; exact Volume.down_periodic ho.pos hp _
  refine le_trans (le_of_eq ?_) hh
  exact prod_congr rfl fun i _ => (Volume.G_periodic hd (Volume.residue_lower reduce_rep i) _).symm

end
end ConformalQFT.Lattice.Bridge.Gain
