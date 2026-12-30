import ConformalQFT.BridgeStepLift
import ConformalPhi4.BMS.QBound
import ConformalPhi4.UV.Nine

/-! Identification on every lifted subset, including disconnected ones.
Only the weighted kernel bound from admissibility is required. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Supported Slice Lift parent lower upper down inNoise)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
attribute [local instance high] siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point)

section
variable (h : A.S.rg.Adm (A.S.rg.input y))

include h in
lemma input_regular (Y : Finset Blk) :
    Regular (stepInputK P.L 0 J.D.cov.C (A.S.rg.input y) Y) := by
  by_cases hy : IsPoly P.L 0 Y
  · let B := max 1 (max P.A N.K₁)
    have hw : (A.S.rg.input y).w.kernelNorm ≤ B :=
      h.kernels.trans ((le_max_left ..).trans (le_max_right ..))
    obtain ⟨Q,hQ⟩ := localQ_activity 9 6 (by decide) (i := 0) P.odd.pos (X := Y)
      (A.S.rg.input y).g (le_max_left ..) hw (D := J.D.C)
      (fun b hb x hx => (J.D.shortDistance b hb x hx).1.trans
        ((le_max_right ..).trans (le_max_right ..))) J.D.reflection_C
    have hq : Regular (localQ (X := Y) (hσ := A.S.rg.hσ) P.L 0 (A.S.rg.input y).g J.D.cov.C
        (A.S.rg.input y).w) := ⟨Order.nine Q,hQ⟩
    exact (hq.mul ((A.trace_bound hy.2).potential_regular MeasurableSet.univ _ _ _).neg.exp).add
      (h.regular Y hy)
  have hz := stepInputK_supported J.D.cov.C (u := A.S.rg.input y) h.support
  rw [show stepInputK P.L 0 J.D.cov.C (A.S.rg.input y) Y = fun _ => 0 from funext (hz _ hy)]
  exact Regular.const _

include h in
lemma work_after :
    stepInputK P.L 0 J.D.cov.Cp (A.S.rg.input (J.flow.f y)) =
      relabelRemainder P.L 0 1
        (concreteK P.L P.odd (scalingDimension ε) J.D.cov J.M.P id (A.S.rg.input y)) := by
  rw [J.flow_eq h]
  refine (Volume.relabel_input P.odd.pos J.D.cov.Cp (J.out y)).trans ?_
  apply congrArg (relabelRemainder P.L 0 1)
  funext Z φ
  exact step_add_back P.L P.odd (scalingDimension ε) J.D.cov J.M.P J.v (A.S.rg.input y) Z φ

end

lemma concrete (φ : Sm) {Z : Finset Blk} (hz : IsPoly P.L 1 Z) :
    let U := layer A J y
    let η := down P.L ε φ
    BMS.finiteStep P.L J.M.P (nb Z) (U.tilde η)
      (fun Y ζ => work A y J.D.cov.C Y (η+ζ))
      (fun x ζ => U.V (η+ζ) x - U.tilde η x) (U.F φ) U.E Z =
    Volume.evalData A
      (concreteK P.L P.odd (scalingDimension ε) J.D.cov J.M.P id (A.S.rg.input y)) Z φ := by
  intro U η
  have hd : 3-4*scalingDimension ε = ε := by unfold scalingDimension; ring
  have hc : -(3-ε)/2 = -(2*scalingDimension ε) := by unfold scalingDimension; ring
  have hcoef : stepRCoef P.L ε J.D.cov J.M.P (A.S.rg.input y) =
      fun X => extractR J.M.P (fun ζ => restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ)
        ((A.S.rg.input y).R X) (A.S.rg.input y).g (A.S.rg.input y).m
        ((P.L:ℝ)^(-(2*scalingDimension ε)) * J.D.cov.Cp 0) := by
    funext X
    rw [stepRCoef,hc]
  simp only [Volume.evalData,concreteK,id_eq,if_pos hz,hd]
  refine Volume.finiteStep_congr P.odd hz.2 ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [dif_pos hx,shrinkField_restrictSmooth]; rfl
  · intro Y hy
    funext ζ
    rw [dif_pos hy,shrinkField_restrictSmooth,work,map_add,add_comm]; rfl
  · intro x hx
    funext ζ
    rw [dif_pos hx,shrinkField_restrictSmooth,difference_local A J y φ]
    unfold Volume.ordinaryP
    rw [input_g A y,input_m A y]; rfl
  · intro l hl W _
    rw [dif_pos hl,restrictField_restrictSmooth]
    dsimp only [U,layer,Mesh.Quotient.Ordinary.continuousLayer,stepF₀,stepF₁]
    erw [hcoef]
    rfl
  · intro l _
    dsimp only [U,layer,Mesh.Quotient.Ordinary.continuousLayer,stepF₀]
    erw [hcoef]

variable {a : ℕ} [NeZero a] [NeZero P.L] (ha : 29 ≤ a) (h : A.S.rg.Adm (A.S.rg.input y))
  {γ : Measure Sm}
  (law : Periodic J.D.Γ ((a:ℝ)*P.L) γ) (lift : Lifts A J a γ)

include ha h law lift in
theorem aligned_step (K : Activities (a*P.L)) (hk : Aligned A y J.D.cov.C K) :
    Aligned A (J.flow.f y) J.D.cov.Cp (update A J y γ K) := by
  intro X f hx φ hp
  let H := fun Y ζ => work A y J.D.cov.C Y (down P.L ε φ + ζ)
  have child (Y) (hy : Y.image (parent a P.L) ⊆ X) : Lift Y (Volume.childLift P.L f) := by
    apply (hx.children (by omega) P.odd (by exact_mod_cast P.L1)).mono
    exact fun _ hi => Volume.mem_child_chart.mpr (hy (mem_image_of_mem _ hi))
  have hm : Volume.Matches A K (stepInputK P.L 0 J.D.cov.C (A.S.rg.input y)) X f :=
    fun Y hy => hk Y _ (child Y hy)
  have hc := hm.copy (input_regular A J y h) hp
  unfold update work
  rw [work_after A J y h]
  by_cases hX : Cluster.Conn Volume.Adj X
  · exact (corner A J y ha h law lift hx hX φ hp (inNoise (L := P.L) ε φ K) H
      (fun Y hy => hc Y (parent_subset hy))).trans
      ((concrete A J y φ (hx.polymer hX P.odd.pos 1)).trans (hx.relabel hX A _ φ).symm)
  have hn : ¬ IsPoly P.L 0 (X.image (Volume.block 0 ∘ f)) := by
    intro hu
    exact hX ((hx.project_blocks 0) ▸ Volume.projected_conn P.odd.pos hu)
  erw [relabelRemainder_supported _ _ hn]
  -- The transported input may be set to zero outside this lift.
  let k : Activities (a*P.L) := fun Y =>
    if Y.image (parent a P.L) ⊆ X then H (Y.image (lower P.L f)) else 0
  have hs : Supported k := by
    intro Y hy
    unfold k
    split
    · next hY =>
      have hn : ¬ IsPoly P.L 0 (Y.image (lower P.L f)) := by
        intro hu
        exact hy (((child Y hY).project_blocks 0) ▸ Volume.projected_conn P.odd.pos hu)
      funext ζ
      exact stepInputK_supported J.D.cov.C (u := A.S.rg.input y) h.support _ hn _
    · rfl
  let p := Volume.ordinaryP (by decide : 2 ≤ 6) (A.S.rg.gbar + y.1) y.2.1 (J.D.cov.C 0)
    ((P.L:ℝ)^(-(2*dim ε))*J.D.cov.Cp 0) (down P.L ε φ) ∘ lower P.L f
  let s := portion A J y a φ
  let s' : Slice a P.L := {s with p := p}
  have he : s.output γ (inNoise (L := P.L) ε φ K) X = s'.output J.M.P k X := by
    unfold Slice.output
    refine congrArg (_ * ·) (Volume.extr_subset (copy_integrated A J law lift hx
      (s := s) (K' := k) (p := p) ?_ ?_))
    · intro Y hy
      rw [show k Y = _ from if_pos hy]
      exact hc Y hy
    intro i hi
    exact Volume.copy_p (NeZero.pos a) P.odd hx (Volume.down_periodic P.odd.pos hp ε)
      (by decide : 2 ≤ 6) _ _ _ _ i hi
  exact he.trans (s'.output_supported J.M.P (by exact_mod_cast P.L1) hs X hX)

end
end ConformalQFT.Lattice.Bridge
