import ConformalQFT.TwistedBare

/-! Absolute integrability for the finite polymer sums. An external
weight with all positive moments can accompany the marked polymer. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj reduce rep block Z Marked inNoise Activities parent localRing reg Local Slice
  HasPowers down lower)
open Cluster Polymer Extraction
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos
local instance (priority := high) productEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] [NeZero L] {γ : Measure Sm}
    {φ ψ : Sm} {r : Sm → ℝ} {κ b : ℝ}

omit [NeZero a] in
lemma reg_enlarge {τ : ℝ} (h : κ ≤ τ) (X : Finset (Volume.Site a)) (φ : Sm) :
    reg κ X φ ≤ reg τ X φ :=
  prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun _ _ => Volume.G_le h _ _)

omit [NeZero a] in
lemma external_bound {A : Finset (Finset (Volume.Site a))}
    (hd : PW (Apart Adj) id A) {U : Activities a}
    (h : ∀ Y, ‖U Y φ‖ ≤ b * r φ * reg (2*κ) Y ψ) :
    ‖(∏ Y ∈ A, U Y) φ‖ ≤ b ^ A.card * r φ ^ A.card * reg (2*κ) (Polymer.U A) ψ := by
  rw [Finset.prod_apply,norm_prod,Volume.reg_U hd,← prod_const,← prod_const,← prod_mul_distrib,
    ← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => h _)

omit [NeZero a] [NeZero L] in
lemma unweighted_bound {U : Activities (a*L)} {ε : ℝ} (ho : Odd L)
    (hu : End.size κ b U) (hb : 0 ≤ b) (hk : 0 ≤ κ) (hp : twistedField a φ)
    (hr : ∀ ζ, 1 ≤ r ζ) (Y) (ζ : Sm) (ht : twistedField (↑(a*L):ℝ) ζ) :
    ‖inNoise (L := L) ε φ U Y ζ‖ ≤ b * r ζ * reg (2*κ) Y (down L ε φ + ζ) := by
  exact (hu.2 Y _ (add_twisted (down_twisted ho.pos ε hp) ht)).trans
    (mul_le_mul (le_mul_of_one_le_right hb (hr ζ)) (reg_enlarge (by linarith) _ _)
      (Volume.reg_pos ..).le (mul_nonneg hb (zero_le_one.trans (hr ζ))))

theorem product_int {s : Slice a L} {U : Activities (a*L)}
    (ht : ∀ᵐ ζ ∂γ, twistedField (↑(a*L):ℝ) ζ)
    (hr : HasPowers γ r)
    (hi : ∀ X : Finset (Volume.Site (a*L)), Integrable (fun ζ => reg (3*κ) X (ψ+ζ)) γ)
    (hl : ∀ Y, U Y ∈ localRing L (Y.image (parent a L)))
    (hp : ∀ i, s.p i ∈ localRing L {parent a L i})
    (hb : 0 ≤ b)
    (hu : ∀ Y ζ, twistedField (↑(a*L):ℝ) ζ →
      ‖U Y ζ‖ ≤ b * r ζ * reg (2*κ) Y (ψ+ζ))
    (hv : ∀ i, ∃ c : ℝ, ∀ ζ, ‖s.p i ζ‖ ≤ c) :
    s.Admissible γ U := by
  refine ⟨hl,fun A hA I _ => ?_⟩
  choose c hc using hv
  let D := b ^ A.card * ∏ i ∈ I, c i
  have hd : 0 ≤ D := mul_nonneg (pow_nonneg hb _)
    (prod_nonneg fun i _ => (norm_nonneg _).trans (hc i 0))
  let u := fun ζ => (r ζ ^ A.card)^3
  have h₁ : Integrable u γ := by simp only [u,← pow_mul]; exact hr.2 _
  let v := fun ζ => reg κ (Polymer.U A) (ψ+ζ)
  have hvp (ζ) (n : ℕ) : v ζ ^ n = reg ((n:ℝ)*κ) (Polymer.U A) (ψ+ζ) :=
    Volume.reg_pow ..
  have h₂ : Integrable (fun ζ => v ζ ^ 3) γ := by
    simp only [hvp,Nat.cast_ofNat]; exact hi _
  have hm : Measurable ((∏ X ∈ A, U X) * ∏ i ∈ I, s.p i) := by
    change Measurable fun ζ => ((∏ X ∈ A, U X) * ∏ i ∈ I, s.p i) ζ
    simp only [Pi.mul_apply,Finset.prod_apply]
    exact (Finset.measurable_prod A fun Y _ => Volume.local_meas (hl Y)).mul
      (Finset.measurable_prod I fun i _ => Volume.local_meas (hp i))
  refine ((h₁.add h₂).const_mul D).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ht] with ζ hz
  have h₃ := external_bound (ψ := ψ+ζ) (U := U) (κ := κ) (r := r) (b := b)
    (mem_fams.mp hA).2.2 (fun Y => hu Y ζ hz)
  · have h₄ : ‖(∏ i ∈ I, s.p i) ζ‖ ≤ ∏ i ∈ I, c i := by
      rw [Finset.prod_apply,norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hc i ζ)
    rw [Pi.mul_apply,norm_mul]
    refine (mul_le_mul h₃ h₄ (norm_nonneg _) ((norm_nonneg _).trans h₃)).trans ?_
    rw [show reg (2*κ) (Polymer.U A) (ψ+ζ) = v ζ ^ 2 from by rw [hvp,Nat.cast_ofNat],
      mul_assoc (b ^ A.card),mul_right_comm (b ^ A.card)]
    exact mul_le_mul_of_nonneg_left
      (Volume.cubic_bound (pow_nonneg (hr.1 ζ) _) (Volume.reg_pos ..).le) hd

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (ha : Odd a) (ho : Odd L)
    (hl : 43 ≤ L) (hsize : 3 ≤ a)

include he hl hsize in
theorem reg_int (k : ℕ) (hk : κ ∈ Set.Ioc 0
    ((mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose / 81))
    (hp : twistedField a φ) (X : Finset (Volume.Site (a*L))) :
    Integrable (fun ζ => reg (3*κ) X (down L ε φ + ζ)) (boxNoise hs F (power ε) ha ho k) := by
  have hh := box_regulator hs hr hB hF hn he ha ho hl hsize k
    (κ := 3*κ) ⟨by linarith [hk.1],by
      rw [← mul_assoc,show (27:ℝ)*3 = 81 by norm_num,mul_comm]
      exact (le_div_iff₀ (by norm_num : (0:ℝ) < 81)).mp hk.2⟩
    (κ' := 3*κ) ⟨by linarith [hk.1],le_rfl⟩ .large (down L ε φ) X
  refine hh.1.congr ?_
  filter_upwards [box_twisted ha ho hs F (power ε) k] with ζ hz
  have ht := add_twisted (down_twisted ho.pos ε hp)
    (show twistedField (↑(a*L):ℝ) ζ by rwa [Nat.cast_mul])
  simp only [Volume.Mode.reg,add_comm ζ]
  exact prod_congr rfl fun i _ => G_twisted ht (Volume.residue_lower Volume.reduce_rep i) _

end
end ConformalQFT.Lattice.Mesh.Quotient
