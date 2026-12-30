import ConformalQFT.BridgeResponseAverage
import ConformalQFT.TwistBringProduct

/-! In a B9 summand, the product over uncovered children is one
potential on a subset of the parent region. Only occupied sites
contribute to the joint regulator. -/
namespace ConformalQFT.Lattice.Bridge.Response
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN
open Cluster Polymer Extraction Reblock
open DCutoff (periodicSet)
open Volume (Activities Pol JetBd Direction children parent lower upper rep down inNoise jr
  h_pos pCost pCost_pos)
open Mesh.Quotient.Marks (Family)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6400
attribute [local instance high] siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a] [NeZero P.L]
  (h : A.S.rg.Adm (A.S.rg.input y)) {X : Finset (Volume.Site a)}
  {V : Activities (a*P.L)} {w : Pol (a*P.L) ℝ}

include h in
theorem uncovered (he : P.A*ε ≤ 1) {φ f : Sm} (hp : φ ∈ periodicSet a)
    (hf : Direction A.S.rg.h X f) (I : Finset (Volume.Site (a*P.L)))
    (hi : ∀ x ∈ I, parent a P.L x ∈ X) :
    let F := fun t : ℝ => Extraction.wt (portion A J y a (φ+t • f)).v I
    ContDiff ℝ 9 F ∧ Jn 9 F 0 ≤ 2^X.card := by
  intro F
  let Z := X.image (upper rep)
  let Y := I.image (lower P.L rep)
  let S := scaledRegion P.L Y
  have hz : ∀ z ∈ Z, z.lev = 0+1 := Volume.upper_level _ _
  have hy : Y ⊆ kids P.L Z := by
    intro z hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    rw [mem_kids P.odd hz,Volume.up_lower]
    exact mem_image_of_mem _ (hi x hx)
  have hs : S ⊆ blockRegion Z := by
    rw [← scaled_kids P.odd hz]
    exact Set.iUnion₂_mono' fun z hY => ⟨z,hy hY,Set.Subset.refl _⟩
  let V := BMS.potential (X := Z) (hσ := A.S.rg.hσ) S
    (((P.L:ℝ)^ε : ℝ)*(A.S.rg.input y).g)
    (((P.L:ℝ)^((3+ε)/2) : ℝ)*(A.S.rg.input y).m) (J.D.cov.Cp 0)
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ Z
  have hV : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) S V :=
    ((shell_est A J).stability Z 1 hz S (scaled_meas P.odd.pos _) hs _ _
      (coupling_range A y h he)).2.2
  have hv : ContDiff ℝ 9 V :=
    (A.trace_bound hz).potential_smooth (scaled_meas P.odd.pos _) _ _ _
  have hd : directionNorm _ _ _ (R f) ≤ A.S.rg.h := by
    refine directionNorm_restrict_le f (h_pos A).le ?_
    intro x hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    exact hf.2 (rep i) (by rwa [Volume.reduce_rep])
  have hF : F = fun t => Complex.exp (-V (R φ + t • R f)) := by
    funext t
    have hq := Volume.partial_potential P.odd A.S.rg.hσ hz hy (φ+t • f) ε J.D.cov
      (A.S.rg.gbar+y.1) y.2.1
    rw [input_g A y,input_m A y] at hq
    rw [← map_smul,← map_add]
    change _ = Complex.exp (-BMS.potential _ _ _ _ _)
    rw [← hq,← sum_neg_distrib,Complex.exp_sum,prod_image (Volume.lower_inj Volume.reduce_rep).injOn]
    refine prod_congr rfl fun i _ => ?_
    have hb := block_weight A J y (hf.line hp t) (lower P.L rep i)
    rw [Volume.Slice.blockV,Volume.residue_lower Volume.reduce_rep] at hb
    exact hb
  rw [hF]
  refine ⟨(hv.neg.cexp).comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have hj := (diagonalJet_le_activityJet _ (h_pos A) hv.neg.cexp (R φ) _ hd
    (n := 9) le_rfl).trans (stableJet hV _)
  have hnon : 0 ≤ quarticOn S (R φ) :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hq := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg A.S.pos.le (by norm_num : (0:ℝ) ≤ 4))) hnon)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hj.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_of_le_one_right (by positivity) hq).trans (pow_le_pow_right₀ one_le_two card_image_le))))

lemma shifted (hv : ∀ Y, JetBd A.S.rg.h (2*P.κ) Y (V Y) (w Y))
    (hn : ∀ Y, 0 ≤ w Y) {Y} (hy : Y ⊆ children P.L X)
    {φ f ζ : Sm} (hp : φ ∈ periodicSet a) (hf : Direction A.S.rg.h X f)
    (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) :
    let g := fun t : ℝ => inNoise (L := P.L) ε (φ+t • f) V Y ζ
    ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤ w Y * jr A Y (down P.L ε φ) ζ ^ 2 := by
  intro g
  have he : g = Volume.along (V Y) (down P.L ε φ + ζ) (down P.L ε f) := by
    funext t
    simp only [g,inNoise,Volume.along,Volume.down_line,add_right_comm _ ζ]
  rw [he]
  have hp' := Volume.down_add_periodic hp hz ε
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  obtain ⟨h₁,h₂⟩ := hv Y _ hp' _ ((hf.down P.odd hd).subset hy)
  rw [show Volume.reg (2*P.κ) Y (down P.L ε φ + ζ) =
    Volume.reg P.κ Y (down P.L ε φ + ζ)^2 by rw [Volume.reg_pow]; norm_num] at h₂
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Volume.reg_pos ..).le (Volume.jr_large A Y hp') _) (hn Y))⟩

include h in
lemma occupied {q : ℝ} (hq : pCost A ≤ q)
    (hv : ∀ Y, JetBd A.S.rg.h (2*P.κ) Y (V Y) (w Y)) (hn : ∀ Y, 0 ≤ w Y)
    {C : Family (a*P.L)} (ho : Ok Volume.Adj C) (hc : occ C ⊆ children P.L X)
    (φ : Sm) (hp : φ ∈ periodicSet a) (f : Sm) (hf : Direction A.S.rg.h X f)
    (ζ : Sm) (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) :
    let H := fun t : ℝ => factors A J y V C (φ+t • f) ζ
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤
      ((∏ Y ∈ C.toLeft, w Y) * q^C.toRight.card) * jr A (occ C) (down P.L ε φ) ζ ^ 2 := by
  intro H
  let F := fun Y (t : ℝ) => inNoise (L := P.L) ε (φ+t • f) V Y ζ
  let G := fun i (t : ℝ) => (portion A J y a (φ+t • f)).p i ζ
  let ψ := down P.L ε φ
  have hF (Y) (hY : Y ∈ C.toLeft) := shifted A hv hn
    (Y := Y) (fun _ hi => hc (mem_union_left _ (mem_U.mpr ⟨_,hY,hi⟩))) hp hf hz
  have hG (i) (hi : i ∈ C.toRight) := p_jet A J y h hp hf hz
    (x := i) (Volume.mem_child_chart.mp (hc (mem_union_right _ hi)))
  have h₁ : ∀ Y ∈ C.toLeft, ContDiff ℝ 9 (F Y) := fun _ hY => (hF _ hY).1
  have h₂ : ∀ i ∈ C.toRight, ContDiff ℝ 9 (G i) := fun _ hi => (hG _ hi).1
  have h₃ : Jn 9 (fun t => ∏ Y ∈ C.toLeft, F Y t) 0 ≤
      (∏ Y ∈ C.toLeft, w Y) * jr A (U C.toLeft) ψ ζ ^ 2 := by
    rw [Volume.family_jr A ho.1,← prod_pow,← prod_mul_distrib]
    exact (Jn_prod_le _ h₁ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) (fun _ hy => (hF _ hy).2))
  have h₄ : Jn 9 (fun t => ∏ i ∈ C.toRight, G i t) 0 ≤
      q^C.toRight.card * jr A C.toRight ψ ζ ^ 2 := by
    rw [jr,← prod_pow,← prod_const,← prod_mul_distrib]
    refine (Jn_prod_le _ h₂ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) fun i hi =>
      (hG _ hi).2.trans ?_)
    exact mul_le_mul hq (le_self_pow₀ (Volume.jr_unit A _ _ _) (by decide))
      (Volume.Mode.reg_pos ..).le ((pCost_pos A).le.trans hq)
  have hs := contDiff_prod h₁
  have ht := contDiff_prod h₂
  refine ⟨hs.mul ht,(Jn_mul_le hs ht 0).trans ((mul_le_mul h₃ h₄ (Jn_nonneg ..)
    ((Jn_nonneg ..).trans h₃)).trans_eq ?_)⟩
  have hj : jr A (occ C) ψ ζ = jr A (U C.toLeft) ψ ζ * jr A C.toRight ψ ζ := by
    unfold jr occ
    convert prod_union (f := fun x => Volume.Mode.joint.reg 6 P.κ (Volume.alpha A) ψ ζ
      (lower P.L rep x)) ho.2.symm using 1
    congr!
  rw [hj,mul_pow,mul_mul_mul_comm]

end
end ConformalQFT.Lattice.Bridge.Response
