import ConformalQFT.TwistRootFine
import ConformalQFT.TwistRootJet

/-! Reblocking with no liftability requirement on the occupied family.
The left and right supports in an admissible term are disjoint. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open JetN Polymer Cluster Extraction Reblock
open Volume (Mode reg lower rep children down parent Slice Local Activities Pol Adj inNoise
  mem_child_chart fibreLoss fluctCost)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
attribute [local irreducible] System.run Shell.covariance meshPotential Volume.fibreLoss Dg
local instance (priority := high) rootProductEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} {h κ p : ℝ}

lemma family_joint {B : Finset (Finset (Volume.Site (a*L)))}
    (hs : PW (Apart Adj) id B) (κ α : ℝ) (ψ ζ : Sm) :
    joint L κ α (U B) ψ ζ = ∏ Y ∈ B, joint L κ α Y ψ ζ := by
  unfold joint U
  convert prod_biUnion (f := fun x => Mode.joint.reg 6 κ α ψ ζ (lower L rep x))
    (Volume.disjoint_of_pw hs) using 1 <;> congr!

variable [NeZero a] (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ)
  {X : Finset (Volume.Site a)} {K : Activities (a*S.L)} {u : Pol (a*S.L) ℝ}

def factors (K : Activities (a*S.L))
    (B : Finset (Finset (Volume.Site (a*S.L)) ⊕ Volume.Site (a*S.L))) (φ ζ : Sm) :=
  (∏ Y ∈ B.toLeft, inNoise (L := S.L) S.ε φ K Y ζ) *
    ∏ x ∈ B.toRight, (slice S g m k a φ).p x ζ

lemma factors_meas (hm : Local K)
    (B : Finset (Finset (Volume.Site (a*S.L)) ⊕ Volume.Site (a*S.L))) (φ : Sm) :
    Measurable (factors S g m k K B φ) :=
  (Finset.measurable_prod _ fun _ _ => Volume.local_meas (hm.noise S.odd S.ε φ _)).mul
    (Finset.measurable_prod _ fun _ _ => Volume.local_meas (slice_local S g m k φ _))

variable (he : S.ε ∈ Set.Ioc (0:ℝ) (1/5)) (hh : 0 < h) (hκ : 0 < κ) (hp : 0 ≤ p)
    (hb : ∀ l, BMS.Order.jointNorm 10 h κ (fluctuationStrength S.L S.ε κ)
      (changeWeight S g m k l) ≤ ENNReal.ofReal p)
    (hk : ∀ Y, JetBd h κ Y (K Y) (u Y)) (hn : ∀ Y, 0 ≤ u Y)
include he hh hκ hp hb hk hn

theorem factors_jet {B : Finset (Finset (Volume.Site (a*S.L)) ⊕ Volume.Site (a*S.L))}
    (ho : Ok Adj B) (hc : occ B ⊆ children S.L X)
    (φ : Sm) (hφ : twistedField a φ) (f : Sm) (hf : Direction h X f)
    (ζ : Sm) (hz : twistedField (↑(a*S.L):ℝ) ζ) :
    let H := fun t : ℝ => factors S g m k K B (φ+t • f) ζ
    ContDiff ℝ 9 H ∧ Jn 9 H 0 ≤
      ((∏ Y ∈ B.toLeft, u Y) * p ^ B.toRight.card) * full S.L S.ε κ X φ ζ := by
  intro H
  let D := fun Y (t : ℝ) => inNoise (L := S.L) S.ε (φ+t • f) K Y ζ
  let G := fun i (t : ℝ) => (slice S g m k a (φ+t • f)).p i ζ
  let ψ := down S.L S.ε φ
  let α := fluctuationStrength S.L S.ε κ
  have hD (Y) (hY : Y ∈ B.toLeft) := shifted_jet S.odd he hκ hφ hf hz hk hn
    (Y := Y) (fun _ hi => hc (mem_union_left _ (mem_U.mpr ⟨_,hY,hi⟩)))
  have hG (i) (hi : i ∈ B.toRight) := p_jet S g m k he hh hp hb hφ hf hz
    (x := i) (mem_child_chart.mp (hc (mem_union_right _ hi)))
  have h₁ : ∀ Y ∈ B.toLeft, ContDiff ℝ 9 (D Y) := fun _ hY => (hD _ hY).1
  have h₂ : ∀ i ∈ B.toRight, ContDiff ℝ 9 (G i) := fun _ hi => (hG _ hi).1
  have h₃ : Jn 9 (fun t => ∏ Y ∈ B.toLeft, D Y t) 0 ≤
      (∏ Y ∈ B.toLeft, u Y) * joint S.L κ α (U B.toLeft) ψ ζ := by
    rw [family_joint ho.1,← prod_mul_distrib]
    exact (Jn_prod_le _ h₁ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) (fun _ hy => (hD _ hy).2))
  have h₄ : Jn 9 (fun t => ∏ i ∈ B.toRight, G i t) 0 ≤
      p ^ B.toRight.card * joint S.L κ α B.toRight ψ ζ := by
    rw [joint,← prod_const,← prod_mul_distrib]
    exact (Jn_prod_le _ h₂ 0).trans (prod_le_prod (fun _ _ => Jn_nonneg ..) (fun _ hi => (hG _ hi).2))
  have hs := contDiff_prod h₁
  have ht := contDiff_prod h₂
  refine ⟨hs.mul ht,(Jn_mul_le hs ht 0).trans ((mul_le_mul h₃ h₄ (Jn_nonneg ..)
    ((Jn_nonneg ..).trans h₃)).trans ?_)⟩
  rw [mul_mul_mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prod_nonneg fun _ _ => hn _) (pow_nonneg hp _))
  have hj : joint S.L κ α (occ B) ψ ζ =
      joint S.L κ α (U B.toLeft) ψ ζ * joint S.L κ α B.toRight ψ ζ := by
    unfold joint occ
    convert prod_union (f := fun x => Mode.joint.reg 6 κ α ψ ζ (lower S.L rep x)) ho.2.symm using 1
    congr!
  rw [← hj]
  exact joint_mono hκ.le (by unfold α fluctuationStrength; positivity) hc ψ ζ

theorem integrated_jet {γ : Measure Sm} (hγ : ∀ᵐ ζ ∂γ, twistedField (↑(a*S.L):ℝ) ζ)
    (hi : ∀ Y : Finset (Volume.Site a), ∀ ψ, Integrable (full S.L S.ε κ Y ψ) γ ∧
      (∫ ζ, full S.L S.ε κ Y ψ ζ ∂γ) ≤ 2^(children S.L Y).card * reg κ Y ψ)
    (hv : ∀ l x, BMS.Order.fieldJet 10 h (baseWeight S g m k l) x ≤ ENNReal.ofReal 2)
    (hm : Local K) (X : Finset (Volume.Site a)) :
    JetBd h κ X (fun φ => (slice S g m k a φ).integrated γ (inNoise (L := S.L) S.ε φ K) X)
      (fluctCost a S.L (fibreLoss S.L) p u X) := by
  unfold Slice.integrated 𝒮 fluctCost
  let v := fun φ => (slice S g m k a φ).v
  let P := fun φ => (slice S g m k a φ).p
  let E := fun w : Sm → ℂ => ∫ ζ, w ζ ∂γ
  refine JetBd.act (G := fun φ => wgt (parent a S.L) Adj univ E (v φ)
    (inNoise (L := S.L) S.ε φ K) (P φ)) (fun B _ hB _ => if_neg hB) ?_ X
  intro B _ ho _
  let Z := supp (cl (parent a S.L)) B
  have hc : occ B ⊆ children S.L Z := fun _ hx => mem_child_chart.mpr (mem_supp_cl hx)
  have ha := jet_average hκ.le hγ (hi Z) (factors S g m k K B) (factors_meas S g m k hm B)
    (mul_nonneg (prod_nonneg fun _ _ => hn _) (pow_nonneg hp _))
    (factors_jet S g m k he hh hκ hp hb hk hn ho hc)
  refine JetBd.mono ?_ (Volume.cost_cover S.odd B hp hn)
  intro φ hφ f hf
  let I := units (parent a S.L) univ Z \ occ B
  have hI : ∀ x ∈ I, parent a S.L x ∈ Z := by
    intro x hx
    have hy := (mem_sdiff.mp hx).1
    rw [units,mem_filter] at hy
    exact hy.2
  obtain ⟨h₁,h₂⟩ := ha φ hφ f hf
  obtain ⟨h₃,h₄⟩ := v_product S g m k he hh hv hφ hf I hI
  simp only [wgt,if_pos ho,E,v,P,Pi.mul_apply,Finset.prod_apply]
  refine ⟨h₁.mul h₃,(Jn_mul_le h₁ h₃ 0).trans ?_⟩
  exact (mul_le_mul h₂ h₄ (Jn_nonneg ..) ((Jn_nonneg ..).trans h₂)).trans_eq (mul_right_comm ..)

end
end ConformalQFT.Lattice.Mesh.Quotient
