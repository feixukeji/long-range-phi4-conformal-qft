import ConformalPhi4.BMS.Regulator
import ConformalPhi4.BMS.CubeSobolev
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Compactness of smooth restrictions in the order-six block field.
Uniform convergence on closed cubes also retains the matching conditions
on edges and vertices, which are invisible to the individual L² norms. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped BoundedContinuousFunction InnerProductSpace

noncomputable section

private def controlled (X : Finset Blk) (R : ℝ) : Set Sm :=
  {φ | ∀ x ∈ X, ∀ a ∈ mi 10, qI x (pa a) φ ≤ R}

private lemma pa_compose (b a : MultiIndex) : pa b * pa a = pa (b+a) := by
  have hc (i j : Fin 3) : Commute (pd i : Module.End ℝ Sm) (pd j) :=
    LinearMap.ext (pd_comm i j)
  have h (i j : Fin 3) := (hc i j).pow_pow (b i) (a j)
  simp only [pa, Pi.add_apply, pow_add]
  rw [((h 2 0).mul_right (h 2 1)).mul_mul_mul_comm, (h 1 0).mul_mul_mul_comm]

private lemma controlled_bounds (X : Finset Blk) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ φ ∈ controlled X R, ∀ x : X, ∀ a ∈ mi 6,
      C2 x.val.pos (pa a φ) ≤ M := by
  obtain ⟨C, hC, hsob⟩ := cube_sobolev 4 le_rfl
  let m := ∑ _x : X, |R|
  let g := ∑ _x : X, ∑ _b : ↥(mi 4), |R|
  refine ⟨Real.sqrt (C * (m + g)), Real.sqrt_nonneg _, fun φ hφ x a ha => ?_⟩
  let v := restrictSmooth 4 (by decide) X (pa a φ)
  have hb (y : X) (b : ↥(mi 4)) : ‖(v.val.ofLp y).ofLp b‖^2 ≤ |R| := by
    change ‖smoothL2 y.val (pa b.val (pa a φ))‖^2 ≤ |R|
    rw [smoothL2_norm_sq, ← Module.End.mul_apply, pa_compose]
    have hba : b.val + a ∈ mi 10 := by
      have h₁ := mem_mi.mp ha
      have h₂ := mem_mi.mp b.property
      rw [mem_mi]
      simp only [Pi.add_apply]
      omega
    exact (hφ y.val y.property _ hba).trans (le_abs_self R)
  have hm : massEnergy v ≤ m := Finset.sum_le_sum fun y _ => hb y (zeroIndex 4)
  have hg : gradientEnergy v ≤ g := by
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ => ?_
    split
    · exact abs_nonneg _
    · exact hb y b
  refine C2_le _ (Real.sqrt_nonneg _) fun b h y hy => Real.le_sqrt_of_sq_le ?_
  let j : ↥(mi 2) := ⟨b, mem_mi.mpr h⟩
  have ht := hsob v x j y hy
  rw [show fieldTrace v x j y = (pa b (pa a φ) : E3 → ℝ) y from
    trace_restrictSmooth (pa a φ) x j hy] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hg) hC.le)
  split
  · exact hm
  · exact (CubeSobolev.mass_nn v).trans hm

private abbrev Piece (x : Blk) := ↥(Flow.FC.cube x.pos) →ᵇ ℝ

private def piece (x : Blk) (φ : Sm) : Piece x :=
  BoundedContinuousFunction.mkOfCompact (resL x.pos φ)

private lemma piece_compact (x : Blk) (A : Set (Piece x)) {M : ℝ}
    (hA : ∀ f ∈ A, ∃ φ : Sm, f = piece x φ ∧ C2 x.pos φ ≤ M) :
    IsCompact (closure A) := by
  refine BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A ?_ ?_
  · intro f y hf
    obtain ⟨φ, rfl, hφ⟩ := hA f hf
    have h := (le_C2 φ (α := 0) (by simp) y.property).trans hφ
    rw [pa_zero] at h
    exact abs_le.mp h
  · refine Metric.equicontinuous_of_continuity_modulus (fun t => 3*M*t)
      (by simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).const_mul (3*M)) _ ?_
    rintro y z ⟨f, hf⟩
    obtain ⟨φ, rfl, hφ⟩ := hA f hf
    rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    exact (C2_lip φ y.property z.property).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ (by norm_num)) (norm_nonneg _))

private abbrev Jets (X : Finset Blk) := ∀ x : X, ↥(mi 6) → Piece x.val

private def jet (X : Finset Blk) (φ : Sm) : Jets X :=
  fun x a => piece x.val (pa a.val φ)

private lemma jet_compact (X : Finset Blk) (R : ℝ) :
    IsCompact (closure (jet X '' controlled X R)) := by
  obtain ⟨M, _, hM⟩ := controlled_bounds X R
  refine Pi.isCompact_closure_iff.mpr fun x => Pi.isCompact_closure_iff.mpr fun a =>
    piece_compact x.val _ (M := M) ?_
  rintro _ ⟨_, ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩, rfl⟩
  exact ⟨_, rfl, hM φ hφ x a.val a.property⟩

/-- Clamp each coordinate to the closed block. This extends a continuous
representative to all of `E3` without changing its values on the block. -/
private def clampCube (x : Blk) : C(E3, ↥(Flow.FC.cube x.pos)) := by
  let lo (i : Fin 3) := (x.pos i : ℝ) - 1/2
  let hi (i : Fin 3) := (x.pos i : ℝ) + 1/2
  let f (y : E3) (i : Fin 3) := max (lo i) (min (y i) (hi i))
  have hf (y : E3) : f y ∈ Flow.FC.cube x.pos :=
    ⟨fun _ => le_max_left _ _, fun i =>
      max_le (show lo i ≤ hi i by unfold lo hi; linarith) (min_le_right _ _)⟩
  have hc : Continuous f := continuous_pi fun i =>
    continuous_const.max ((continuous_apply i).min continuous_const)
  exact ⟨fun y => ⟨f y, hf y⟩, hc.subtype_mk hf⟩

private lemma clamp_mem (x : Blk) {y : E3} (hy : y ∈ Flow.FC.cube x.pos) :
    clampCube x y = ⟨y, hy⟩ := by
  apply Subtype.ext
  funext i
  change max ((x.pos i : ℝ) - 1/2) (min (y i) ((x.pos i : ℝ) + 1/2)) = y i
  rw [min_eq_left (hy.2 i), max_eq_right (hy.1 i)]

private def toBlock (x : Blk) : Piece x →L[ℝ] BlockL2 x :=
  (BoundedContinuousFunction.toLp 2 (volume.restrict (cb x)) ℝ).comp
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ (clampCube x))

private lemma toBlock_ae (x : Blk) (f : Piece x) :
    (toBlock x f : E3 → ℝ) =ᵐ[volume.restrict (cb x)] fun y => f (clampCube x y) :=
  BoundedContinuousFunction.coeFn_toLp 2 _ ℝ (f.compContinuous (clampCube x))

private lemma toBlock_piece (x : Blk) (φ : Sm) : toBlock x (piece x φ) = smoothL2 x φ := by
  apply Lp.ext
  filter_upwards [toBlock_ae x (piece x φ), smoothL2_ae x φ, ae_restrict_mem (cb_meas x)]
    with y h₁ h₂ hy
  rw [h₁, h₂, clamp_mem x (cb_sub_cube hy)]
  rfl

private def data {X : Finset Blk} (u : Jets X) : FieldData 6 X :=
  WithLp.toLp 2 fun x => WithLp.toLp 2 fun a => toBlock x.val (u x a)

private lemma data_jet (X : Finset Blk) (φ : Sm) :
    data (jet X φ) = (restrictSmooth 6 (by decide) X φ).val := by
  apply WithLp.ofLp_injective
  funext x
  apply WithLp.ofLp_injective
  funext a
  exact toBlock_piece x.val (pa a.val φ)

private lemma continuous_piece_at {X : Finset Blk} (x : X) (a : ↥(mi 6)) :
    Continuous (fun u : Jets X => u x a) :=
  (continuous_apply a).comp (continuous_apply x)

private lemma continuous_data (X : Finset Blk) : Continuous (data (X := X)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_))
  exact (toBlock x.val).continuous.comp (continuous_piece_at x a)

private lemma continuous_coord {X : Finset Blk} (x : X) (a : ↥(mi 6)) :
    Continuous (fun u : Jets X => ((data u).ofLp x).ofLp a) :=
  (toBlock x.val).continuous.comp (continuous_piece_at x a)

private lemma continuous_value {X : Finset Blk} (x : X) (a : ↥(mi 6)) (y : E3) :
    Continuous (fun u : Jets X => u x a (clampCube x.val y)) :=
  (continuous_apply _).comp
    (BoundedContinuousFunction.continuous_coe.comp (continuous_piece_at x a))

private def lowIndex (a : ↥(mi 2)) : ↥(mi 6) :=
  ⟨a.val, mem_mi.mpr ((mem_mi.mp a.property).trans (by decide))⟩

/-- Weak integration by parts and equality of the traces on intersections
are closed conditions on the continuous representatives. -/
private lemma data_mem {X : Finset Blk} {R : ℝ} {u : Jets X}
    (hu : u ∈ closure (jet X '' controlled X R)) :
    data u ∈ BMS.Field 6 (by decide) X := by
  refine ⟨?_, ⟨fun x a y => u x (lowIndex a) (clampCube x.val y), ?_, ?_⟩⟩
  · intro x a ψ hψ
    have he : EqOn (fun v : Jets X =>
        ⟪((data v).ofLp x).ofLp a, smoothL2 x.val ψ⟫_ℝ)
        (fun v => (-1:ℝ) ^ order a.val *
          ⟪((data v).ofLp x).ofLp (zeroIndex 6), smoothL2 x.val (testDeriv a.val ψ)⟫_ℝ)
        (jet X '' controlled X R) := by
      rintro _ ⟨φ, _, rfl⟩
      simp only [data_jet]
      exact (restrictSmooth 6 (by decide) X φ).property.1 x a ψ hψ
    exact he.closure ((continuous_coord x a).inner continuous_const)
      (continuous_const.mul ((continuous_coord x _).inner continuous_const)) hu
  · intro x a
    exact ⟨((u x (lowIndex a)).continuous.comp (clampCube x.val).continuous).continuousOn,
      (toBlock_ae x.val (u x (lowIndex a))).symm⟩
  · intro x y a z hx hy
    have he : EqOn (fun v : Jets X => v x (lowIndex a) (clampCube x.val z))
        (fun v => v y (lowIndex a) (clampCube y.val z)) (jet X '' controlled X R) := by
      rintro _ ⟨φ, _, rfl⟩
      rw [clamp_mem x.val hx, clamp_mem y.val hy]
      rfl
    exact he.closure (continuous_value x _ _) (continuous_value y _ _) hu

theorem compact_restrictions (X : Finset Blk) (R : ℝ) :
    IsCompact (closure {v : BMS.Field 6 (by decide) X | ∃ φ : Sm, v = restrictSmooth 6 (by decide) X φ ∧
      ∀ x ∈ X, ∀ a ∈ mi 10, qI x (pa a) φ ≤ R}) := by
  let K := closure (jet X '' controlled X R)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (jet_compact X R)
  let F (u : K) : BMS.Field 6 (by decide) X := ⟨data u.val, data_mem u.property⟩
  have hc : Continuous F :=
    ((continuous_data X).comp continuous_subtype_val).subtype_mk fun u => data_mem u.property
  have hk := isCompact_range hc
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  rintro _ ⟨φ, rfl, hφ⟩
  exact ⟨⟨jet X φ, subset_closure ⟨φ, hφ, rfl⟩⟩, Subtype.ext (data_jet X φ)⟩

end
end ConformalQFT.Lattice.Mesh
