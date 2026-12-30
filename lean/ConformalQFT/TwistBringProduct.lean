import ConformalQFT.TwistBringAverage

/-! Products with the regulator at twice the ordinary strength. On a
compatible family all regulator factors are charged to occupied sites. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Cluster Polymer Extraction Reblock
open Volume (Mode Adj children parent lower rep down inNoise Activities Pol)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
attribute [local irreducible] System.run Shell.covariance meshPotential
local instance (priority := high) bringEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

abbrev Family (n : ℕ) := Finset (Finset (Volume.Site n) ⊕ Volume.Site n)

variable {a : ℕ} [NeZero a] (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ)
    {X : Finset (Volume.Site a)} {V : Activities (a*S.L)} {w : Pol (a*S.L) ℝ}
    {h κ q : ℝ}

lemma occupied_product (he : S.ε ∈ Set.Ioc (0:ℝ) (1/5)) (hh : 0 < h) (hk : 0 < κ)
    (hq : 0 ≤ q) (hb : ∀ l, BMS.Order.jointNorm 10 h κ (fluctuationStrength S.L S.ε κ)
      (changeWeight S g m k l) ≤ ENNReal.ofReal q)
    (hv : ∀ Y, JetBd h (2*κ) Y (V Y) (w Y)) (hn : ∀ Y, 0 ≤ w Y)
    {D : Family (a*S.L)} (ho : Ok Adj D) (hc : occ D ⊆ children S.L X)
    (φ : Sm) (hφ : twistedField a φ) (f : Sm) (hf : Direction h X f)
    (ζ : Sm) (hz : twistedField (↑(a*S.L):ℝ) ζ) :
    let H := fun t : ℝ => factors S g m k V D (φ+t • f) ζ
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤
      ((∏ Y ∈ D.toLeft, w Y) * q^D.toRight.card) * jr S.L S.ε κ (occ D) φ ζ ^ 2 := by
  intro H
  let F := fun Y (t : ℝ) => inNoise (L := S.L) S.ε (φ+t • f) V Y ζ
  let G := fun i (t : ℝ) => (slice S g m k a (φ+t • f)).p i ζ
  let ψ := down S.L S.ε φ
  let α := fluctuationStrength S.L S.ε κ
  have hF (Y) (hY : Y ∈ D.toLeft) := shifted_jet S.odd he (by positivity : 0 < 2*κ)
    hφ hf hz hv hn (Y := Y) (fun _ hi => hc (mem_union_left _ (mem_U.mpr ⟨_,hY,hi⟩)))
  have hG (i) (hi : i ∈ D.toRight) := p_jet S g m k he hh hq hb hφ hf hz
    (x := i) (Volume.mem_child_chart.mp (hc (mem_union_right _ hi)))
  have h₁ : ∀ Y ∈ D.toLeft, ContDiff ℝ 9 (F Y) := fun _ hY => (hF _ hY).1
  have h₂ : ∀ i ∈ D.toRight, ContDiff ℝ 9 (G i) := fun _ hi => (hG _ hi).1
  have h₃ : Jn 9 (fun t => ∏ Y ∈ D.toLeft, F Y t) 0 ≤
      (∏ Y ∈ D.toLeft, w Y) * jr S.L S.ε κ (U D.toLeft) φ ζ ^ 2 := by
    rw [jr_pow,Nat.cast_ofNat,jr,family_joint ho.1,← prod_mul_distrib]
    exact (Jn_prod_le _ h₁ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) (fun _ hy => (hF _ hy).2))
  have h₄ : Jn 9 (fun t => ∏ i ∈ D.toRight, G i t) 0 ≤
      q^D.toRight.card * jr S.L S.ε κ D.toRight φ ζ ^ 2 := by
    rw [jr,joint,← prod_pow,← prod_const,← prod_mul_distrib]
    refine (Jn_prod_le _ h₂ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) fun i hi =>
      (hG _ hi).2.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ ?_ (by decide)) hq))
    exact (one_G hk.le _ _).trans (joint_single hk.le (by unfold fluctuationStrength; positivity) _ _ _)
  have hs := contDiff_prod h₁
  have ht := contDiff_prod h₂
  refine ⟨hs.mul ht,(Jn_mul_le hs ht 0).trans ((mul_le_mul h₃ h₄ (Jn_nonneg ..)
    ((Jn_nonneg ..).trans h₃)).trans_eq ?_)⟩
  have hj : jr S.L S.ε κ (occ D) φ ζ =
      jr S.L S.ε κ (U D.toLeft) φ ζ * jr S.L S.ε κ D.toRight φ ζ := by
    unfold jr joint occ
    convert prod_union (f := fun x => Mode.joint.reg 6 κ α ψ ζ (lower S.L rep x)) ho.2.symm using 1
    congr!
  rw [hj,mul_pow,mul_mul_mul_comm]

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
