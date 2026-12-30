import ConformalPhi4.Volume.Torus
import ConformalPhi4.TheoremDShell
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! Finite range of the genuine periodized shell. All periodic copies of a
closed coarse block are allowed in a local observable. -/
open MeasureTheory ProbabilityTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC ConformalPhi4.Lattice Polymer Reblock Classical

variable {a L : ℕ} {D : DCutoff} {Δ : ℝ} {γ : Measure Sm}

def InBox (L : ℕ) (u : Grid) (x : R3) : Prop :=
  ∀ i, |x i - L * (u i : ℝ)| ≤ (L:ℝ)/2

def region (L : ℕ) (X : Finset (Site a)) : Set R3 :=
  {x | ∃ u : Grid, reduce a u ∈ X ∧ InBox L u x}

abbrev ShellLaw (D : DCutoff) (Δ : ℝ) (a L : ℕ) (γ : Measure Sm) :=
  D.Gaussian Δ L 1 (a-3) γ

lemma side_shell (ha : 3 ≤ a) : DCutoff.side L 1 (a-3) = (a:ℝ) * L := by
  rw [DCutoff.side,pow_one,Nat.cast_sub ha]
  push_cast
  ring

lemma shell_cov (ha : 3 ≤ a) (h : ShellLaw D Δ a L γ) (x y : R3) :
    (∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂γ) =
    ∑' z : Grid, D.P Δ (L:ℝ)⁻¹ 1 (x-y + DCutoff.shift ((a:ℝ)*L) z) := by
  rw [h.2.2.2.1,pow_one,side_shell ha]

/-- A nonzero image term forces contact with that specific translate. -/
theorem contact_of_image (hL : 1 ≤ L) {u v z : Grid} {x y : R3}
    (hx : InBox L u x) (hy : InBox L v y)
    (hne : D.P Δ (L:ℝ)⁻¹ 1 (x-y + DCutoff.shift ((a:ℝ)*L) z) ≠ 0) (i : Fin 3) :
    |u i - v i + (a:ℤ) * z i| ≤ 1 := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hp := zero_lt_one.trans_le hl
  let w := x-y + DCutoff.shift ((a:ℝ)*L) z
  have ht : ‖w‖ < (L:ℝ) := by
    by_contra! he
    apply hne
    apply D.P_support _ _ (by positivity) (inv_le_one_of_one_le₀ hl)
    rw [le_inv_mul_iff₀ hp,mul_one]; exact he
  have hw : |x i - y i + a * (L:ℝ) * (z i : ℝ)| < L :=
    (PiLp.norm_apply_le w i).trans_lt ht
  have hb : |(L:ℝ) * ((u i : ℝ) - v i + a * (z i : ℝ))| < L * (2:ℝ) := by
    rw [abs_lt] at hw ⊢
    have h₁ := abs_le.mp (hx i)
    have h₂ := abs_le.mp (hy i)
    constructor <;> linarith
  rw [abs_mul,abs_of_pos hp] at hb
  have h₂ : |u i - v i + (a:ℤ) * z i| < 2 := by exact_mod_cast (lt_of_mul_lt_mul_left hb hp.le)
  omega

theorem shell_zero (ha : 3 ≤ a) (hL : 1 ≤ L) (h : ShellLaw D Δ a L γ)
    {X Y : Finset (Site a)} (hap : Apart Adj X Y)
    {x y : R3} (hx : x ∈ region L X) (hy : y ∈ region L Y) :
    ∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂γ = 0 := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  rw [shell_cov ha h]
  refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans tsum_zero
  intro z
  by_contra hne
  refine hap _ hu _ hv fun i => ⟨_,contact_of_image hL hx hy hne i,?_⟩
  simp [reduce]

/-- Width at most a−2 in block centres leaves one whole shell range free,
including the boundary case where the covariance is zero. -/
theorem shell_local (ha : 3 ≤ a) (hL : 1 ≤ L) (h : ShellLaw D Δ a L γ)
    {u v : Grid} {x y : R3} (hx : InBox L u x) (hy : InBox L v y)
    (hb : ∀ i, |u i - v i| ≤ (a:ℤ)-2) :
    (∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂γ) = D.P Δ (L:ℝ)⁻¹ 1 (x-y) := by
  rw [shell_cov ha h,tsum_eq_single (0 : Grid)]
  · have hz : DCutoff.shift ((a:ℝ)*L) 0 = 0 := by ext; simp [DCutoff.shift]
    rw [hz,add_zero]
  intro z hz
  by_contra hne
  apply hz
  funext i
  have h₁ := abs_le.mp (contact_of_image hL hx hy hne i)
  have h₂ := abs_le.mp (hb i)
  have ht : |(a:ℤ)*z i| < a := by rw [abs_lt]; omega
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at ht
  change z i = 0
  by_contra he
  exact (not_lt_of_ge (le_mul_of_one_le_right (Nat.cast_nonneg a : (0:ℤ) ≤ a)
    (show 1 ≤ |z i| from abs_pos.mpr he))) ht

def observe (S : Set R3) (φ : Sm) (x : S) := DCutoff.eval φ x

lemma measurable_observe (S : Set R3) : Measurable (observe S) :=
  measurable_pi_lambda _ fun x => ev_meas_at (WithLp.ofLp x.val)

theorem shell_indep (ha : 3 ≤ a) (hL : 1 ≤ L) (h : ShellLaw D Δ a L γ)
    {X Y : Finset (Site a)} (hap : Apart Adj X Y) :
    IndepFun (observe (region L X)) (observe (region L Y)) γ := by
  have := h.1
  let f (x : region L X) (φ : Sm) := DCutoff.eval φ x
  let g (y : region L Y) (φ : Sm) := DCutoff.eval φ y
  have hg : IsGaussianProcess (Sum.elim f g) γ := by
    let p : (region L X) ⊕ (region L Y) → R3 := Sum.elim Subtype.val Subtype.val
    have he : Sum.elim f g = (fun x φ => DCutoff.eval φ x) ∘ p := by
      funext i; cases i <;> rfl
    rw [he]; exact h.2.1.comp_right p
  refine hg.indepFun_of_covariance_eq_zero
    (fun x => (ev_meas_at (WithLp.ofLp x.val)).aemeasurable)
    (fun y => (ev_meas_at (WithLp.ofLp y.val)).aemeasurable) ?_
  intro x y
  have hx : HasGaussianLaw (f x) γ := h.2.1.hasGaussianLaw_eval x.val
  have hy : HasGaussianLaw (g y) γ := h.2.1.hasGaussianLaw_eval y.val
  rw [covariance_eq_sub hx.memLp_two hy.memLp_two,
    show (∫ φ, f x φ ∂γ) = 0 from h.2.2.1 _,zero_mul,sub_zero]
  exact shell_zero ha hL h hap x.property y.property

def localRing (L : ℕ) (X : Finset (Site a)) : Subring (Sm → ℂ) where
  carrier := {f | ∃ F : (region L X → ℝ) → ℂ, Measurable F ∧ f = F ∘ observe (region L X)}
  one_mem' := ⟨fun _ => 1,measurable_const,rfl⟩
  zero_mem' := ⟨fun _ => 0,measurable_const,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨fun x => f x + g x,hf.add hg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨fun x => f x * g x,hf.mul hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨fun x => -f x,hf.neg,rfl⟩

/-- B9 factorization for the periodic law, with complex-valued weights. -/
theorem shell_fluct (ha : 3 ≤ a) (hL : 1 ≤ L) (h : ShellLaw D Δ a L γ) :
    Fluct (Adj (a := a)) (Pi.constRingHom Sm ℂ) (fun f => ∫ φ, f φ ∂γ)
      (fun f => Integrable f γ) (localRing L) where
  const := fun a b => integral_const_mul a b
  one := by have := h.1; change (∫ _ : Sm, (1 : ℂ) ∂γ) = 1; simp
  int_zero := integrable_zero _ _ _
  int_add := fun ha hb => ha.add hb
  int_const := fun a {_} hb => hb.const_mul a
  add := fun ha hb => integral_add ha hb
  mono := by
    rintro X Y hXY _ ⟨F,hF,rfl⟩
    have hs : region L X ⊆ region L Y := by
      rintro x ⟨u,hu,hx⟩
      exact ⟨u,hXY hu,hx⟩
    let r (f : region L Y → ℝ) (x : region L X) := f ⟨x.val,hs x.property⟩
    exact ⟨F ∘ r,hF.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _),rfl⟩
  indep := by
    rintro X Y hap _ ⟨F,hF,rfl⟩ _ ⟨G,hG,rfl⟩
    exact ((shell_indep ha hL h hap).comp hF hG).integral_mul_eq_mul_integral
      (hF.comp (measurable_observe _)).aestronglyMeasurable
      (hG.comp (measurable_observe _)).aestronglyMeasurable

end
end ConformalPhi4.Volume
