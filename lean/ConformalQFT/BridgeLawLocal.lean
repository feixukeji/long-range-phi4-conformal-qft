import ConformalQFT.BridgePeriod
import ConformalQFT.TwistedRegulator

/-! A nonzero image forces contact on the quotient. A consistent
lift then forces its image index to be zero. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Adj observe liftedRegion Lift localRing Mode lower rep InBox reduce region measurable_observe)
open Polymer
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

variable {K ε : ℝ} {L a : ℕ} {d : CovarianceData K 6 L ε} {γ : Measure Sm}

lemma image_contact (hL : 1 ≤ L) {u v z : Volume.Grid} {x y : R3}
    (hx : InBox L u x) (hy : InBox L v y)
    (hne : DCutoff.eval d.Γ (x-y + DCutoff.shift ((a:ℝ)*L) z) ≠ 0) (i : Fin 3) :
    |u i - v i + (a:ℤ)*z i| ≤ 1 := by
  have hpos : (0:ℝ) < L := by exact_mod_cast hL
  let w := x-y + DCutoff.shift ((a:ℝ)*L) z
  have ht : ‖w‖ < (L:ℝ) := lt_of_not_ge fun hi => hne (d.support w.ofLp hi)
  have hw : |x i - y i + a * (L:ℝ) * (z i : ℝ)| < L := (PiLp.norm_apply_le w i).trans_lt ht
  have hb : |(L:ℝ) * ((u i : ℝ) - v i + a * (z i : ℝ))| < L * (2:ℝ) := by
    rw [abs_lt] at hw ⊢
    have h₁ := abs_le.mp (hx i)
    have h₂ := abs_le.mp (hy i)
    constructor <;> linarith
  rw [abs_mul,abs_of_pos hpos] at hb
  have h₂ : |u i - v i + (a:ℤ)*z i| < 2 := by exact_mod_cast (lt_of_mul_lt_mul_left hb hpos.le)
  omega

lemma periodic_zero (hL : 1 ≤ L) (h : Periodic d.Γ ((a:ℝ)*L) γ)
    {X Y : Finset (Volume.Site a)} (hap : Apart Adj X Y)
    {x y : R3} (hx : x ∈ region L X) (hy : y ∈ region L Y) :
    ∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂γ = 0 := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  rw [h.2.2.2.1]
  refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans tsum_zero
  intro z
  by_contra hn
  refine hap _ hu _ hv fun i => ⟨_,image_contact hL hx hy hn i,?_⟩
  simp [reduce]

lemma periodic_indep (hL : 1 ≤ L) (h : Periodic d.Γ ((a:ℝ)*L) γ)
    {X Y : Finset (Volume.Site a)} (hap : Apart Adj X Y) :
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
    (fun x => (ev_meas_at x.val.ofLp).aemeasurable)
    (fun y => (ev_meas_at y.val.ofLp).aemeasurable) ?_
  intro x y
  have hx : HasGaussianLaw (f x) γ := h.2.1.hasGaussianLaw_eval x.val
  have hy : HasGaussianLaw (g y) γ := h.2.1.hasGaussianLaw_eval y.val
  rw [covariance_eq_sub hx.memLp_two hy.memLp_two,show (∫ φ, f x φ ∂γ) = 0 from h.2.2.1 _,
    zero_mul,sub_zero]
  exact periodic_zero hL h hap x.property y.property

theorem periodic_fluct {γ : Measure Sm} (hL : 1 ≤ L) (ha : 3 ≤ a) (h : Periodic d.Γ ((a:ℝ)*L) γ) :
    Reblock.Fluct (Adj (a := a)) (Pi.constRingHom Sm ℂ) (fun f => ∫ φ, f φ ∂γ)
      (fun f => Integrable f γ) (localRing L) where
  const := fun a b => integral_const_mul a b
  one := by have := h.1; change (∫ _ : Sm, (1:ℂ) ∂γ) = 1; simp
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
    let _ : NeZero a := ⟨by omega⟩
    rintro X Y hap _ ⟨F,hF,rfl⟩ _ ⟨G,hG,rfl⟩
    exact ((periodic_indep hL h hap).comp hF hG).integral_mul_eq_mul_integral
      (hF.comp (measurable_observe _)).aestronglyMeasurable
      (hG.comp (measurable_observe _)).aestronglyMeasurable

lemma lifted_covariance (hL : 1 ≤ L) (ha : 3 ≤ a) (h : Periodic d.Γ ((a:ℝ)*L) γ)
    {X : Finset (Volume.Site a)} {f : Volume.Site a → Volume.Grid} (hx : Lift X f)
    {x y : R3} (hx' : x ∈ liftedRegion L X f) (hy' : y ∈ liftedRegion L X f) :
    (∫ φ, DCutoff.eval φ x * DCutoff.eval φ y ∂γ) = DCutoff.eval d.Γ (x-y) := by
  obtain ⟨u,hu,h₁⟩ := hx'
  obtain ⟨v,hv,h₂⟩ := hy'
  rw [h.2.2.2.1,tsum_eq_single (0 : Volume.Grid)]
  · have hz : DCutoff.shift ((a:ℝ)*L) 0 = 0 := by ext; simp [DCutoff.shift]
    rw [hz,add_zero]
  intro z hz
  by_contra hn
  have hc := image_contact hL h₁ h₂ hn
  have ht : Adj u v := by
    rw [← hx.sectionOn u hu,← hx.sectionOn v hv]
    exact fun i => ⟨_,hc i,by simp [reduce]⟩
  apply hz
  funext i
  have h₃ := abs_le.mp (hc i)
  have h₄ := abs_le.mp (hx.edges _ hu _ hv ht i)
  have hb : |(a:ℤ)*z i| < a := by rw [abs_lt]; omega
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hb
  change z i = 0
  by_contra he
  exact (not_lt_of_ge (le_mul_of_one_le_right (Nat.cast_nonneg a : (0:ℤ) ≤ a)
    (show 1 ≤ |z i| from abs_pos.mpr he))) hb

theorem periodic_lift (M : FluctuationLaw d) {γ : Measure Sm} (hL : 1 ≤ L) (ha : 3 ≤ a)
    (h : Periodic d.Γ ((a:ℝ)*L) γ) {X : Finset (Volume.Site a)}
    {f : Volume.Site a → Volume.Grid} (hx : Lift X f) :
    γ.map (observe (liftedRegion L X f)) = M.P.map (observe (liftedRegion L X f)) := by
  refine Volume.observe_eq h.2.1 (M.gaussian.comp_right (WithLp.ofLp : R3 → E3))
    (fun x _ => h.2.2.1 x) (fun x _ => M.centered _) ?_
  intro x hx' y hy'
  exact (lifted_covariance hL ha h hx hx' hy').trans (M.covariance x.ofLp y.ofLp).symm

end
end ConformalQFT.Lattice.Bridge
