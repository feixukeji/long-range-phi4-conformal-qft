import ConformalQFT.MeshDomain
import ConformalQFT.MeshPerturbed
import ConformalPhi4.BMS.Contours

/-! Extraction of a reblocked activity in the joint and fluctuation
norms. The disk for each local counterterm is chosen before the
comparison coupling, and is the same at all mesh depths. -/
namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation BMS.Order.StepReg BMS.Order.Stability
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
attribute [local irreducible] BMS.Order.Readout.count BMS.Order.Stability.rcount Dg

variable {σ n L k : ℕ} {hσ : 2 ≤ σ} {ε d c η J A T C κ R r : ℝ}
    {z : ℂ} {star : Bool} {F : ℝ → ℝ} {u : Input σ hσ} {a : Coefficients}

lemma disk_bound (hs : 4 ≤ σ) (hC : 0 < C) (hS : Sob σ hσ C) (ho : Odd L)
    (hJ : 1 ≤ J) (hT : 0 < T) (hk : 0 < κ) (H : Scales n L A J ε c d)
    (hc : ∀ y, |cov F ε L k y| ≤ J) (hc' : ∀ y, |cov F ε L (k+1) y| ≤ J)
    (hgm : InCouplingRange A d (1/6) u.g u.m)
    (ha : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i, ‖a X i‖ ≤ T*d^(11/4-η))
    (hR : 0 < R) (hv : vacuumCost L J T * powers r ≤ Real.log 2)
    (hm : R * powers r ≤ margin n L J T C κ) (hz : Fits star d η z r) :
    let Δ := scalingDimension ε
    let D := cov F ε L (k+1) 0
    let v := added F (power ε) L k
    let g := scalePower L Δ 4*u.g
    let m := scalePower L Δ 2*u.m
    let H' := L^k
    let f := localMark (hσ := hσ) H' L Δ D v g a z
    Counterterm.Stable n (H'*L) L star (width star L ε c d) κ R g m D f ∧
      ∀ l : Blk, l.lev = 1 → ‖Step.vacuum H' L Δ D v g a z l‖ ≤ Real.log 2 := by
  intro Δ D v g m H' f
  have hj := zero_lt_one.trans_le hJ
  have hpow := powers_pos hz.pos
  have h₀ := hz.amount_le H.2.2.1
  have h₁ : amount d η z ≤ powers r := h₀.trans
    (mul_le_of_le_one_right hpow.le (by cases star; exact H.2.2.1.2; exact le_rfl))
  obtain ⟨hg,hg',hm'⟩ := H.scaled ho.pos hgm
  have hw := (H.width_data hJ ho.pos star).1
  have hd' : d ≤ cap n J ^ 4 := by
    unfold cap; rw [max_eq_right hJ]; exact hw.small
  have hh' : d * (width star L ε c d)^4 ≤ cap n J ^ 4 := by
    unfold cap; rw [max_eq_right hJ]; exact hw.hs
  constructor
  · refine stable_disk (F := F) hs hC.le hS ho H.1 k hj hc hc' hT hk H.2.2.1 hd' hw.hp hh'
      hg hg' hm' ha hR.le ?_
    cases star
    · exact Or.inl ((mul_le_mul_of_nonneg_left h₀ hR.le).trans
        ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hm H.dp.le)))
    · exact Or.inr ⟨(mul_le_mul_of_nonneg_left h₁ hR.le).trans hm,rfl,
        (BMS.Order.reference_bounds ho.pos H.ep).2⟩
  · exact fun l _ => (vacuum_bound (F := F) H.1 ho k hj hT H.dp hc hc' hg' ha z l).trans
      ((mul_le_mul_of_nonneg_left h₁ (vacuumCost_pos L hj hT).le).trans hv)

theorem after_extraction (hs : 4 ≤ σ) (hC : 0 < C) (hS : Sob σ hσ C) (ho : Odd L)
    (hJ : 1 ≤ J) (hT : 0 < T) (hk : 0 < κ) (H : Scales n L A J ε c d)
    (hc : ∀ y, |cov F ε L k y| ≤ J) (hc' : ∀ y, |cov F ε L (k+1) y| ≤ J)
    (hgm : InCouplingRange A d (1/6) u.g u.m)
    (ha : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ i, ‖a X i‖ ≤ T*d^(11/4-η))
    (hR : 0 < R) (hR' : 3+54*BMS.Order.Extract.fee n L 0 ≤ R)
    (hv : vacuumCost L J T * powers r ≤ Real.log 2)
    (hm : R * powers r ≤ margin n L J T C κ) (hz : Fits star d η z r)
    (S : ∀ X : Finset Blk, BMS.Field σ hσ X → ℂ)
    (hreg : ∀ X, Reg n (S X)) (hsupp : SupportedOnPolymers L 1 S) :
    let Δ := scalingDimension ε
    let D := cov F ε L (k+1) 0
    let v := added F (power ε) L k
    let g := scalePower L Δ 4*u.g
    let m := scalePower L Δ 2*u.m
    let H' := L^k
    let f := localMark (hσ := hσ) H' L Δ D v g a z
    let w := width star L ε c d
    let E := Step.vacuum H' L Δ D v g a z
    let out := Counterterm.applyStep (H'*L) L g m D S f E
    polymerNorm L 1 4 (fun X => BMS.Order.Fluct.output star n w κ (S X)) ≤ ENNReal.ofReal (1/54) →
    polymerNorm L 1 0 (fun X => BMS.Order.Extract.charge n w κ star X (out X)) ≤ ENNReal.ofReal 1 := by
  intro Δ D v g m H' f w E out ht
  have hM : Odd H' := ho.pow
  have hp : 1 ≤ BMS.Order.Extract.unit L 0 := by
    rw [BMS.Order.Extract.unit,Real.rpow_zero,one_mul]
    exact one_le_pow₀ (by exact_mod_cast ho.pos)
  have hh : 0 < w := (H.width_data hJ ho.pos star).1.hp
  obtain ⟨hd,he⟩ := disk_bound (u := u) hs hC hS ho hJ hT hk H hc hc' hgm ha hR hv hm hz
  have hf (W l) : ContDiff ℝ n (f W l) := (mark_reg (n := n) hM ho hs Δ D v g a z W l).smooth
  have ht' : polymerNorm L 1 (0+4) (fun X => BMS.Order.Extract.charge n w κ star X (S X)) ≤
      ENNReal.ofReal (1/54) := by rw [zero_add]; exact ht
  exact (Counterterm.estimate (hM.mul ho) hs ho.pos hp hh hk.le hR' hf hd he
    (fun Y => (hreg Y).smooth) hsupp ht').trans ((add_le_add_left ht' _).trans
      (BMS.Order.Interpolation.extraction_cost hR hR'))

end
end ConformalQFT.Lattice.Mesh.Contour
