import ConformalPhi4.WardSourceCov
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! Independence of coarse components for the autonomous shell on the
infinite lattice. Regions include the closed fine cubes. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.BoxStep
noncomputable section
open Flow Flow.FC Tiling Polymer Reblock Extraction Cluster Step Classical
set_option maxHeartbeats 1200000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {M : FluctuationLaw D} {X Y Z : Finset Blk} {x y : Blk} {ho : Odd L}

def region (L : ℕ) (Z : Finset Blk) : Set E3 :=
  {p | ∃ x : Blk, x.lev = 0 ∧ up (L := L) x ∈ Z ∧ p ∈ cube x.pos}

lemma close_contact (ho : Odd L) {p q : E3} (hx : x.lev = 0) (hy : y.lev = 0)
    (hp : p ∈ cube x.pos) (hq : q ∈ cube y.pos) (hd : euclideanLength (p-q) < L) :
    Tch L (up (L := L) x) (up (L := L) y) := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  intro i
  have h₁ := abs_le.mp ((mem_cube.mp (shrink_cube ho x ⟨_,hp,rfl⟩)) i)
  have h₂ := abs_le.mp ((mem_cube.mp (shrink_cube ho y ⟨_,hq,rfl⟩)) i)
  have h₃ : |p i - q i| < L := (PiLp.norm_apply_le (WithLp.toLp 2 (p-q) : R3) i).trans_lt hd
  have h₄ : |(L:ℝ)⁻¹ * (p i - q i)| < 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hl),inv_mul_lt_iff₀ hl,mul_one]; exact h₃
  simp only [Pi.smul_apply,smul_eq_mul] at h₁ h₂
  rw [abs_lt,mul_sub] at h₄
  have hu : |(((up (L := L) x).pos i:ℤ):ℝ) - (up (L := L) y).pos i| < 2 := by
    rw [abs_lt]; constructor <;> linarith
  have hu' : |(up (L := L) x).pos i - (up (L := L) y).pos i| ≤ 1 := by
    have h : |(up (L := L) x).pos i - (up (L := L) y).pos i| < 2 := by exact_mod_cast hu
    omega
  have he (x : Blk) (hx : x.lev = 0) : (up (L := L) x).lev = 1 := by simp [up,hx]
  rw [ctr,ctr,side,side,he x hx,he y hy,pow_one,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  linarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg L : (0:ℤ) ≤ L)]

def observe (S : Set E3) (φ : Sm) (p : S) := (φ : E3 → ℝ) p

lemma measurable_observe (S : Set E3) : Measurable (observe S) :=
  measurable_pi_lambda _ fun _ => ev_meas_at _

theorem independent (M : FluctuationLaw D) (ho : Odd L) (hap : Apart (Tch L) X Y) :
    IndepFun (observe (region L X)) (observe (region L Y)) M.P := by
  have := M.probability
  let f (x : region L X) (φ : Sm) := (φ : E3 → ℝ) x.val
  let g (y : region L Y) (φ : Sm) := (φ : E3 → ℝ) y.val
  have hg : IsGaussianProcess (Sum.elim f g) M.P := by
    let p : (region L X) ⊕ (region L Y) → E3 := Sum.elim Subtype.val Subtype.val
    have he : Sum.elim f g = (fun x (φ : Sm) => (φ : E3 → ℝ) x) ∘ p := by
      funext i; cases i <;> rfl
    rw [he]; exact M.gaussian.comp_right p
  refine hg.indepFun_of_covariance_eq_zero (fun x => (ev_meas_at x.val).aemeasurable)
    (fun y => (ev_meas_at y.val).aemeasurable) ?_
  intro p q
  have hp : HasGaussianLaw (f p) M.P := M.gaussian.hasGaussianLaw_eval p.val
  have hq : HasGaussianLaw (g q) M.P := M.gaussian.hasGaussianLaw_eval q.val
  rw [covariance_eq_sub hp.memLp_two hq.memLp_two,
    show (∫ φ, f p φ ∂M.P) = 0 from M.centered _,zero_mul,sub_zero]
  refine (M.covariance p.val q.val).trans (D.support _ (le_of_not_gt fun hd => ?_))
  obtain ⟨x,hx,hX,hp⟩ := p.property
  obtain ⟨y,hy,hY,hq⟩ := q.property
  exact hap _ hX _ hY (close_contact ho hx hy hp hq hd)

def ringAt (L : ℕ) (X : Finset Blk) : Subring (Sm → ℂ) where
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

theorem fluct (M : FluctuationLaw D) (ho : Odd L) :
    Fluct (Tch L) (Pi.constRingHom Sm ℂ) (fun f => ∫ φ, f φ ∂M.P)
      (fun f => Integrable f M.P) (ringAt L) where
  const := fun a b => integral_const_mul a b
  one := by have := M.probability; change (∫ _ : Sm, (1 : ℂ) ∂M.P) = 1; simp
  int_zero := integrable_zero _ _ _
  int_add := fun ha hb => ha.add hb
  int_const := fun a {_} hb => hb.const_mul a
  add := fun ha hb => integral_add ha hb
  mono := by
    rintro X Y hXY _ ⟨F,hF,rfl⟩
    have hs : region L X ⊆ region L Y := by
      rintro x ⟨u,hu,hx,h⟩
      exact ⟨u,hu,hXY hx,h⟩
    let r (f : region L Y → ℝ) (x : region L X) := f ⟨x.val,hs x.property⟩
    exact ⟨F ∘ r,hF.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _),rfl⟩
  indep := by
    rintro X Y hap _ ⟨F,hF,rfl⟩ _ ⟨G,hG,rfl⟩
    exact ((independent M ho hap).comp hF hG).integral_mul_eq_mul_integral
      (hF.comp (measurable_observe _)).aestronglyMeasurable
      (hG.comp (measurable_observe _)).aestronglyMeasurable

end
end ConformalPhi4.BMS.BoxStep
