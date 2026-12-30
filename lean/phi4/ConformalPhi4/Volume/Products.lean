import ConformalPhi4.Volume.NoiseBound

/-! A common scalar majorant for every compatible product in B9. -/
open MeasureTheory Finset Filter
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Reblock Extraction Cluster Polymer Classical

local instance (priority := high) productEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {r : Sm → ℝ} {K : Sm → Activities (a*P.L)}

omit [NeZero a] [NeZero P.L] in
lemma vp_bound (h : A.Critical g m) (n : ℕ) (i : Site (a*P.L)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ φ, ‖(actual a A g m n φ).v i‖ ≤ b ∧
      ∀ ζ, ‖(actual a A g m n φ).p i ζ‖ ≤ b := by
  let c := D.P (scalingDimension ε) 0 1 0
  let t := (P.L:ℝ)^(-(2*scalingDimension ε))*c
  obtain ⟨B,hB⟩ := bare_bound (quartic_pos h n) (massTerm A g m n) c i
  obtain ⟨C,hC⟩ := bare_bound (quartic_pos h n) (massTerm A g m n) t i
  have hb := (norm_nonneg _).trans (hB 0)
  have hc := (norm_nonneg _).trans (hC 0)
  refine ⟨B+C,add_nonneg hb hc,fun φ => ⟨(hC _).trans (le_add_of_nonneg_left hb),fun ζ => ?_⟩⟩
  exact (norm_sub_le _ _).trans (add_le_add (hB _) (hC _))

def HasPowers (γ : Measure Sm) (r : Sm → ℝ) :=
  (∀ ζ, 0 ≤ r ζ) ∧ ∀ n : ℕ, Integrable (fun ζ => r ζ ^ n) γ

def NoiseLocal (a : ℕ) (L : ℕ) (K : Sm → Activities (a*L)) :=
  ∀ φ Y, K φ Y ∈ localRing L (Y.image (parent a L))

def integrand (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (K : Sm → Activities (a*P.L))
    (S : Finset (Finset (Site (a*P.L)))) (I : Finset (Site (a*P.L))) (φ : Sm) :=
  (∏ Y ∈ S, K φ Y) * ∏ i ∈ I, (actual a A g m n φ).p i

def liftedG (_A : D.Dynamics P ε) (X : Finset (Site a)) (φ ζ : Sm) :=
  ∏ x ∈ children P.L X, G 6 P.κ (ζ + down P.L ε φ) (lower P.L rep x)

lemma liftedG_cube (A : D.Dynamics P ε) (X : Finset (Site a)) (φ ζ : Sm) :
    liftedG A X φ ζ ^ 3 =
    ∏ x ∈ children P.L X, G 6 (3*P.κ) (ζ + down P.L ε φ) (lower P.L rep x) := by
  simp only [liftedG,G,← prod_pow,← Real.exp_nat_mul,Nat.cast_ofNat,mul_assoc]

lemma liftedG_eq (A : D.Dynamics P ε) (X : Finset (Site a)) {φ ζ : Sm}
    (hp : φ ∈ periodicSet a) (hz : ζ ∈ periodicSet (↑(a*P.L):ℝ)) :
    liftedG A X φ ζ = reg P.κ (children P.L X) (down P.L ε φ + ζ) := by
  rw [liftedG,add_comm ζ]
  exact prod_congr rfl fun x _ => G_periodic (down_add_periodic hp hz ε)
    (residue_lower reduce_rep x) _

variable (ha : 3 ≤ a) (h : A.Critical g m) (n : ℕ)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (81*P.κ) (81*P.κ')) (hr : HasPowers γ r) (hk : NoiseBound a A r K)
    (hl : NoiseLocal a P.L K)
include ha h law H hr hk hl

theorem product_bound (S : Finset (Finset (Site (a*P.L)))) (I : Finset (Site (a*P.L)))
    (hd : PW (Apart Adj) id S) (X : Finset (Site a)) (hx : U S ⊆ children P.L X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ periodicSet a,
      Integrable (integrand A g m n K S I φ) γ ∧
      ‖∫ ζ, integrand A g m n K S I φ ζ ∂γ‖ ≤ C * reg P.κ X φ := by
  obtain ⟨b,hb,he⟩ := hk.product S hd
  choose c hc hc' using vp_bound (a := a) h n
  let B := b * ∏ i ∈ I, c i
  have hB : 0 ≤ B := mul_nonneg hb (prod_nonneg (fun _ _ => hc _))
  let u := fun ζ => (r ζ ^ S.card)^3
  have hu : Integrable u γ := by simp only [u,← pow_mul]; exact hr.2 _
  have hu' (ζ) : 0 ≤ u ζ := pow_nonneg (pow_nonneg (hr.1 ζ) _) _
  let d : ℝ := 2 ^ (children P.L X).card
  refine ⟨B * ((∫ ζ, u ζ ∂γ) + d),mul_nonneg hB
    (add_nonneg (integral_nonneg hu') (pow_nonneg zero_le_two _)),fun φ hp => ?_⟩
  let F := integrand A g m n K S I φ
  have hm : Measurable F := by
    unfold F integrand
    change Measurable fun ζ => ((∏ Y ∈ S, K φ Y) * ∏ i ∈ I, (actual a A g m n φ).p i) ζ
    simp only [Pi.mul_apply,Finset.prod_apply]
    exact (Finset.measurable_prod _ (fun _ _ => local_meas (hl φ _))).mul
      (Finset.measurable_prod _ fun i _ => local_meas (actual_local n A g m φ i))
  let v := fun ζ => liftedG A X φ ζ ^ 3
  have hv : Integrable v γ ∧ (∫ ζ, v ζ ∂γ) ≤ d * reg P.κ X φ := by
    simp only [v,liftedG_cube]; exact periodic_triple ha law H X φ
  have hbnd : ∀ᵐ ζ ∂γ, ‖F ζ‖ ≤ B * (u ζ + v ζ) := by
    filter_upwards [law.2.2.2.2] with ζ hz
    rw [side_shell ha,← Nat.cast_mul] at hz
    have h₁ := (he φ hp ζ hz).trans (mul_le_mul_of_nonneg_left
      (reg_mono (mul_nonneg zero_le_two P.κp.le) hx _) (mul_nonneg hb (pow_nonneg (hr.1 ζ) _)))
    have h₂ : ‖(∏ i ∈ I, (actual a A g m n φ).p i) ζ‖ ≤ ∏ i ∈ I, c i := by
      rw [Finset.prod_apply,norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (hc' i φ).2 ζ)
    unfold F integrand
    rw [Pi.mul_apply,norm_mul]
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
    have heq : reg (2*P.κ) (children P.L X) (down P.L ε φ + ζ) = liftedG A X φ ζ ^ 2 := by
      rw [liftedG_eq A X hp hz,reg_pow]; norm_num
    rw [heq, mul_assoc b, mul_right_comm b]
    refine mul_le_mul_of_nonneg_left (cubic_bound (pow_nonneg (hr.1 ζ) _)
      (prod_nonneg fun _ _ => (Real.exp_pos _).le)) hB
  have hi := (hu.add hv.1).const_mul B
  have hi' : Integrable F γ := hi.mono' hm.aestronglyMeasurable hbnd
  refine ⟨hi', (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi'.norm hi hbnd).trans ?_)⟩
  rw [integral_const_mul,Pi.add_def,integral_add hu hv.1,mul_assoc B,add_mul]
  have hg : 1 ≤ reg P.κ X φ := one_le_prod (fun i _ => siteG_one P.κp.le φ i)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_right (integral_nonneg hu') hg) hv.2) hB

theorem admissible {φ : Sm} (hp : φ ∈ periodicSet a) :
    (actual a A g m n φ).Admissible γ (K φ) := by
  refine ⟨hl φ,fun S hs I _ => ?_⟩
  have hx : U S ⊆ children P.L (univ : Finset (Site a)) :=
    fun _ _ => mem_child_chart.mpr (mem_univ _)
  obtain ⟨_,_,hb⟩ := product_bound ha h n law H hr hk hl S I (mem_fams.mp hs).2.2 univ hx
  exact (hb φ hp).1

end
end ConformalPhi4.Volume
