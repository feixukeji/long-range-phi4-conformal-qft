import ConformalQFT.TwistedTelescope
import ConformalQFT.TwistGain

/-! Read the small-field hypotheses for the final measure and the
one-block estimate from the same moving box. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Activities Local Supported At RootBound Pol reg)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance Shell.fluctuation meshPotential
  JetMass torus seed weights
local instance (priority := high) baseEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] {h κ d η : ℝ}
    {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {S : System} [NeZero S.L] {g m δ θ A : ℝ} {k : ℕ}

lemma from_root {U : Activities a} (hl : Local U) (hL : 1 ≤ L) (hh : 0 ≤ h)
    {w : Pol a ℝ} (hw : Supported w) (hb : RootBound ((L:ℝ)^5) w d)
    (hn : 0 ≤ η) (he : d ≤ η) (hj : ∀ X, JetBd h κ X (U X) (w X)) :
    End.size κ η U := by
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  refine ⟨fun X => Volume.local_meas (hl X),fun X φ hp => evaluate (mono (hj X) ?_) hh hp⟩
  by_cases hx : Cluster.Conn Volume.Adj X
  · obtain ⟨i,hi⟩ := hx.1
    refine le_trans (le_mul_of_one_le_left (hb.nonneg X) (one_le_pow₀
      (one_le_pow₀ h₁ : (1:ℝ) ≤ (L:ℝ)^5) (n := X.card))) (le_trans ?_ ((hb.bound i).trans he))
    exact single_le_sum (f := fun Y : Finset (Volume.Site a) => ((L:ℝ)^5)^Y.card*w Y)
      (fun Y _ => mul_nonneg (by positivity) (hb.nonneg Y))
      (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hi⟩)
  rw [hw _ hx]
  exact hn

omit [NeZero a] in
lemma large_size {U : Activities a} (hh : End.size κ d U) (hk : 0 ≤ κ) (hd : 0 ≤ d) :
    End.size (2*κ) d U :=
  ⟨hh.1,fun X φ hp => (hh.2 X φ hp).trans
    (mul_le_mul_of_nonneg_left (reg_enlarge (by linarith : κ ≤ 2*κ) X φ) hd)⟩

def Coordinates (S : System) (g m η : ℝ) :=
  ∀ k, let s := S.stage g k
       let u := S.run g m k
       s.x/2 ≤ u.g.re ∧ ‖u.g‖ ≤ 2*s.x ∧ ‖u.m‖ ≤ s.x ∧
       u.g.re ∈ Set.Ioc 0 η ∧ |u.m.re| ≤ u.g.re

omit [NeZero S.L] in
lemma coordinates (hL : 180 ≤ S.L) (h : ∀ k, scales S g k A)
    (hu : ∀ k, inStage S g m k A) (hx : ∀ k, (S.stage g k).x ≤ η/2) :
    Coordinates S g m η := by
  intro k s u
  have hp : 0 < s.x := (h k).dp
  have hl : 180 ≤ (S.L:ℝ) := by exact_mod_cast hL
  have he : ‖u.g-(s.x:ℂ)‖ ≤ s.x/2 := (hu k).1.1
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  rw [Complex.sub_re,Complex.ofReal_re] at hr
  have hn := (norm_sub_norm_le ..).trans he
  rw [Complex.norm_real,Real.norm_of_nonneg hp.le] at hn
  have hm : (S.L:ℝ)^2 * ‖u.m‖ ≤ s.x :=
    (mul_le_mul_of_nonneg_left (hu k).1.2 (sq_nonneg _)).trans (h k).msmall
  have hm' : ‖u.m‖ ≤ s.x/2 := by
    have h₂ : 2 ≤ (S.L:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h₂ (norm_nonneg u.m),hm]
  have h₃ : s.x ≤ η/2 := hx k
  have h₄ := (le_abs_self _).trans (Complex.abs_re_le_norm u.g)
  refine ⟨by linarith,by linarith,by linarith,⟨by linarith,by linarith⟩,?_⟩
  exact (Complex.abs_re_le_norm _).trans (by linarith)

def Background (S : System) [NeZero S.L] (g m δ θ η : ℝ) :=
  ∀ k : ℕ, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
    let s := S.stage g k
    let U := torus hs S g m k ha
    Single s.h (fun i φ => weights S g m k a φ i) ∧ End.size S.κ η U ∧
    ∃ u : Pol a ℝ, Supported u ∧ RootBound ((S.L:ℝ)^5) u (δ*θ) ∧
      ∀ Y, JetBd s.h S.κ Y (U Y) (u Y)

theorem background_of_roots (hA : 1 ≤ A) (hc : S.c ≤ Gain.radiusCap hA)
    (hcov : ∀ k, CovBound (depth S k) A (C S k)) (h : ∀ k, scales S g k A)
    (hu : ∀ k, inStage S g m k A) (hx : ∀ k, (S.stage g k).x ≤ Gain.couplingCap hA)
    (hη : 0 < η) (D : ℝ) (hsml : ∀ k, D*(S.stage g k).x^(1/2:ℝ) ≤ min (δ*θ) η)
    (hroot : ∀ k, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
      let s := S.stage g k
      Roots S.L s.h s.t S.κ (torus hs S g m k ha) (D*s.x^(1/2:ℝ)) (D*s.x^2)) :
    Background hs S g m δ θ η := by
  intro k a _ ha hb s U
  have hr := hroot k ha hb
  have hh := h k
  have H := couplings hh (hu k) hcov
  have hf : s.x*s.h^4 ≤ (Gain.radiusCap hA)^4 :=
    (BMS.Order.radius_fourth hh.dp S.c).trans_le (pow_le_pow_left₀ hh.cp.le hc _)
  refine ⟨?_,?_,root_smaller hs (ha := ha) hr ((hsml k).trans (min_le_left ..))⟩
  · unfold weights
    exact site_jet (H := depth S k) S.odd.pow hA hh.dp (hx k) H.re H.gnorm H.mnorm
      (hcov k 0).1 hh.hp hf
  obtain ⟨hl,_,u,_,hs',_,hb',_,hj,_⟩ := hr
  exact from_root hl S.odd.pos hh.hp.le hs' hb' hη.le ((hsml k).trans (min_le_right ..)) hj

lemma all_seeds (hk : 0 ≤ S.κ) (hsml : δ*θ ≤ 1) (hu : Background hs S g m δ θ η) :
    SeedBound hs S g m := by
  intro k a _ ha hsize D ψ hp C hc
  obtain ⟨hv,_,u,_,hb,hj⟩ := hu k ha hsize
  exact seed_mass hs hv hk ⟨hb.nonneg,fun i => (hb.bound i).trans hsml⟩ zero_le_one hj D hp hc

lemma unshifted (hu : SeedBound hs S g m) (k : ℕ) (ha : Odd a) (hsize : 29 ≤ a)
    (D : Finset Blk) :
    JetMass S.L (S.stage g k).h (2*S.κ) (seed hs S g m k ha D 0) (price S.L D.card) := by
  simpa only [one_mul] using hu k ha hsize D 0 (twisted_zero _) 1 (fun X => (Volume.reg_zero ..).le)

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
