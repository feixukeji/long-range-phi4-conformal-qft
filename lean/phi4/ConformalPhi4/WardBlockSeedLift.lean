import ConformalPhi4.WardBlockSeed

/-! Local agreement of the periodic derivative of the uncovered
factor. This includes clouds crossing a cut in the torus. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) seedLiftEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

variable [NeZero P.L] {k : Family A} (hk : values k = A.bulkInput g m n)
  (hc : A.Critical g m) (hy : y.lev = 0)

lemma single_unit_congr {ι : Type} {T : ι → ι → Prop} {Λ : Finset ι} {b : ι}
    {v v' : ι → ℂ} (h : v b = v' b) (K : Finset ι → ℂ) (Y : Finset ι) :
    unitA T Λ v K {b} Y = unitA T Λ v' K {b} Y := by
  refine sum_congr rfl fun S _ => congrArg (· * _) (prod_congr rfl fun i hi => ?_)
  rwa [mem_singleton.mp (mem_sdiff.mp hi).1]

include hk in
omit [NeZero P.L] in
lemma unit_mark_at (w : CellWeight A) (φ : Sm) (X : Finset Blk) :
    evalData A (BMS.Unit.mark P.L w k {y}) X φ =
      unitA (Tch P.L) X (BMS.Unit.cell w (restrictSmooth A.S.rg.σ A.S.rg.hσ X φ))
        (plainData A (A.bulkInput g m n) φ) {y} X := by
  let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ X φ
  have h := BMS.Unit.eval_mark (L := P.L) (v := w) (K := k) (B := {y}) ψ subset_rfl
  rw [BMS.Unit.eval,dif_pos subset_rfl] at h
  refine h.trans (unit_congr (fun _ _ => rfl) ?_ _)
  intro Y hY
  rw [readSub,dif_pos hY,plainData,evalData,← hk]
  unfold ψ
  rw [restrictField_restrictSmooth]; rfl

include hk hc hy in
lemma pinned_agrees (w : CellWeight A) :
    Agrees A (pinnedUnit A g m n y w) (BMS.Unit.mark P.L w k {y}) := by
  intro X hx
  have hb : Level {y} := by simpa [Level] using hy
  obtain ⟨r,hx',hb'⟩ := ((window_eventually hx).and (window_eventually hb)).exists
  filter_upwards [eventually_ge_atTop 29,eventually_ge_atTop (2*r+2)] with a ha hs _ φ hp
  rw [unit_mark_at hk]
  obtain ⟨p,hi,he,hp',hl,hlev⟩ := window_repr hs
  have hn := he X hx'
  have hm := he {y} hb'
  by_cases hB : project a {y} ⊆ project a X
  swap
  · have hnb : ¬ {y} ⊆ X := fun h => hB (projection_subset a h)
    exact (show pinnedUnit A g m n y w a (project a X) φ = 0 from
      by_contra fun h => hB (unit_contains h)).trans
      (by_contra fun h => hnb (unit_contains (Ne.symm h)))
  have hsub := chart_contains a hx'
  let v := fun z : Blk => pinnedCell a A y w (residue a z) φ
  have hv (i) (_ : i ∈ project a X) : v (p i) = pinnedCell a A y w i φ := by
    unfold v; rw [hp']
  have ht (i) (hi : i ∈ project a X) (j) (hj : j ∈ project a X) :
      Tch P.L (p i) (p j) ↔ Adj i j :=
    (same_touch P.odd.pos (hlev _) (hlev _)).trans (hl.adj_iff (hsub hi) (hsub hj)).symm
  have hK (Y) (hY : Y ⊆ project a X) : plainData A (A.bulkInput g m n) φ (Y.image p) =
      atField (torusK A g m n a) φ Y := by
    rw [atField,torusK_eq hc n ha (hl.mono (hY.trans hsub)) hp,
      show block 0 ∘ (Blk.pos ∘ p) = p from funext fun i => Blk.ext (hlev i).symm rfl]; rfl
  have h₁ := unit_image hi ht hB hv hK
  rw [hn,hm] at h₁
  have hyX : y ∈ X := singleton_subset_iff.mp (by rw [← hm,← hn]; exact image_mono p hB)
  refine h₁.symm.trans (single_unit_congr ?_ _ _)
  rw [BMS.Unit.cell,dif_pos hyX,restrictField_restrictSmooth]
  exact if_pos rfl

def pinnedDerivative (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (x : A.Tangent) :
    Sequence := fun a _ => pinnedUnit A g m n y (dotCell A g m n x) a -
      pinnedUnit A g m n y (fun _ _ => 0) a

include hc hy in
theorem pinned_derivative_agrees (n : ℕ) (x : A.Tangent) :
    Agrees A (pinnedDerivative A g m n y x) (cellInsertion A g m n y x) := by
  obtain ⟨w,hw⟩ := hc.represents n
  have he : values (A := A) w = A.bulkInput g m n := hw
  intro X hX
  filter_upwards [pinned_agrees he hc hy (dotCell A g m n x) X hX,
    pinned_agrees he hc hy (fun _ _ => 0) X hX] with a h₁ h₂ _ φ hp
  rw [pinnedDerivative,Pi.sub_apply,Pi.sub_apply,h₁ φ hp,h₂ φ hp,cellInsertion_eq he]
  rfl

def cellDirection (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (x : A.Tangent)
    (φ : Sm) := dotCell A g m n x y (restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ)

lemma pinned_derivative_at (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk)
    (x : A.Tangent) (φ : Sm) (Y : Finset (Site a)) :
    pinnedDerivative A g m n y x a Y φ =
      cellDirection A g m n y x φ * BulkGas.around Adj univ
        (atField (torusK A g m n a) φ) (residue a y) Y := by
  let i := residue a y
  let v := fun j => pinnedCell a A y (fun _ _ => 0) j φ
  let dv := fun j => pinnedCell a A y (dotCell A g m n x) j φ
  have he : BulkGas.cellPath v dv i 1 = dv := by
    funext j
    by_cases h : j = residue a y <;> simp [BulkGas.cellPath,v,dv,pinnedCell,i,h]
  have h := BulkGas.cell_diff (T := Adj) (Λ := univ) (y := i) v dv
    (atField (torusK A g m n a) φ) 1 Y
  rw [he,one_mul,unit_local (subset_univ Y),unit_local (subset_univ Y)] at h
  have hd : dv i = cellDirection A g m n y x φ := if_pos rfl
  rw [hd] at h
  unfold pinnedDerivative pinnedUnit
  simp only [Pi.sub_apply,project,image_singleton]
  exact h

end
end ConformalPhi4.Volume
