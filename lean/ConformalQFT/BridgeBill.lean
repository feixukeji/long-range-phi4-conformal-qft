import ConformalQFT.BridgeValue

/-! The price of one insertion step is independent of the shell and
of the period. The constant term can be removed as soon as the support
has contracted to the central block. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local Supported At Carries Controlled JetBd Room RootBound bulkConstant)
open FluctuationLaw (smearSource smearSource_measurable)
open Mesh.Quotient (PairData center error expCost expCost_pos)
open Mesh.Quotient.Marks (price price_pos bill next_center center_at)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] RG.Shell.step Volume.fibreLoss Dg

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε κ T b M R d : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a]

lemma Mass.congr {V W : Activities a} (h : Mass A κ V b)
    (he : ∀ X φ, φ ∈ DCutoff.periodicSet a → V X φ = W X φ) : Mass A κ W b := by
  obtain ⟨w,hn,hs,hj⟩ := h
  exact ⟨w,hn,hs,fun X => (hj X).congr (he X)⟩

def cheap (P : Plan N) (ε : ℝ) :=
  bulkConstant P * ε^(1/2:ℝ) ≤ 1 ∧ bulkConstant P * ε^(1/2:ℝ) * price P.L 1 ≤ 1/32

theorem cheap_small (P : Plan N) : ∀ᶠ ε in 𝓝[>] (0:ℝ), cheap P ε := by
  have he : Tendsto (fun ε : ℝ => bulkConstant P * ε^(1/2:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),mul_zero] using
      (((continuous_id.rpow_const (by intros; right; norm_num : ∀ x : ℝ, x ≠ 0 ∨
        (0:ℝ) ≤ 1/2)).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.const_mul (bulkConstant P))
  have ht := he.mul_const (price P.L 1)
  rw [zero_mul] at ht
  exact (he.eventually_le_const one_pos).and (ht.eventually_le_const (by norm_num : (0:ℝ) < 1/32))

variable (A) (J : A.S.rg.Shell) (y : A.S.rg.Point)

lemma units (hs : cheap P ε) (hr : Room A) (ha : 29 ≤ a) (hy : A.S.rg.size y ≤ 1/4)
    {K : Activities a} (hk : Uniform A K) (he : Aligned A y J.D.cov.C K) :
    (∀ B, Mass A P.κ (seed A y (J.D.cov.C 0) K B 0) (price P.L B.card)) ∧
    Mass A P.κ (seed A y (J.D.cov.C 0) K center 0 - singleUnit A y (J.D.cov.C 0) a) (1/32) := by
  have hy' := hy.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hu := seed_line A J y (a := a) hr.small hy'
  have h := (roots A J y ha hy' hr hk he).1
  have hp := mul_pos (Volume.bulkConstant_pos P) (Real.rpow_pos_of_pos A.small.pos (1/2))
  exact ⟨seed_mass A y hu _ (h.replace (by positivity) h.nonneg (fun _ => le_rfl) hs.1) hk.2.2.2.1,
    (seed_gain A y hu _ h hk.2.2.2.1 ⟨hp,hs.1⟩).increase hs.2⟩

variable [NeZero P.L] {γ : Measure Sm} {K : Activities (a*P.L)}
    {B : Finset Blk} {u : E3 → ℝ}

def Gain (γ : Measure Sm) (a : ℕ) [NeZero a] :=
  ∀ W : Activities (a*P.L), Local W → Supported W → At 0 W → ∀ b ≥ (0:ℝ),
    Mass A (2*P.κ) W b → ‖projectValue (P := P) (a := a) γ W‖ ≤ b ∧
    Mass A P.κ (principal A J y γ W - projectValue (P := P) (a := a) γ W •
      principalUnit A J y a) (b/8)

def Estimates (T : ℝ) :=
  cheap P ε ∧ 0 < T ∧ Volume.TerminalRoom A ∧ Available P ε ∧
  ∀ (J : A.S.rg.Shell) (y : A.S.rg.Point), A.S.rg.size y ≤ 1/4 →
    ∀ a : ℕ, ∀ [NeZero a], 29 ≤ a → ∀ K : Activities (a*P.L), Uniform A K →
      Aligned A y J.D.cov.C K → Gain A J y (law A J a) a ∧ Response A J y (law A J a) K T

lemma pay (hγ : GoodLaw A J a γ) (ha : 29 ≤ a) (hy : A.S.rg.size y ≤ 1/4)
    (hk : Uniform A K) (hgain : Gain A J y γ a) (hr : Response A J y γ K T) (ht : 0 < T)
    (hB : IsPoly P.L 0 B) (hj : Volume.Located B u) (hM : 0 < M) (hm : Volume.mass u ≤ M)
    (hm' : M ≤ R)
    (hseed : Mass A P.κ (seed A y (J.D.cov.C 0) K B 0) (price P.L B.card))
    (hnext : Mass A P.κ (seed A (J.flow.f y) (J.D.cov.Cp 0) (update A J y γ K) center 0 -
      singleUnit A (J.flow.f y) (J.D.cov.Cp 0) a) (1/32))
    {p : PairData (a*P.L)} (hl : Local p.2) (hw : Agree.Placed p.2 B)
    (hd : 0 < d) (hp : Mass A (2*P.κ) p.2 d) :
    let q := transfer A J y γ K B (smearSource u) p
    ‖q.1-p.1‖ ≤ d ∧ Mass A (2*P.κ) q.2 (bill B T (expCost N.K₁ R)
      (price P.L B.card) M d ‖p.1‖) := by
  intro q
  have := hγ.1.1
  let E := expCost N.K₁ R
  have hE : 0 < E := expCost_pos _ _
  let f := smearSource u
  let U := seed A y (J.D.cov.C 0) K B 0
  let V := seed A (J.flow.f y) (J.D.cov.Cp 0) (update A J y γ K) center 0
  have hu : Measurable f := smearSource_measurable hj.1
  have he : Measurable (Mesh.Quotient.exponent f) := hu.exp.complex_ofReal
  have he' : Measurable (error f) := he.sub measurable_const
  obtain ⟨hg,hz,hv⟩ := smear_estimate (shell_centered A J (by omega) hγ.1) hj.1
  have h₀ := (show 0 ≤ Volume.mass u from integral_nonneg fun _ => abs_nonneg _)
  obtain ⟨r,hc,hr'⟩ := envelope hu hg hz N.kp.le hM hm'
    (hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hm 2) N.kp.le))
  obtain ⟨x,hx⟩ := hB.1.1
  have h₁ := hr.2 _ hl hw.2 _ (hw.1 x hx) d hd hp
  have h₂ := h₁.2 (E*M) (by positivity) _ he' ⟨r,hc,hr'⟩
  have h₃ := h₁.2 (1+E*M) (by positivity) _ he ⟨r,hc,fun ζ => by
    have h := norm_add_le (error f ζ) 1
    rw [show error f ζ = Mesh.Quotient.exponent f ζ - 1 from rfl,sub_add_cancel,norm_one] at h
    exact h.trans (by rw [add_mul,one_mul,add_comm]; exact add_le_add (hc.lower ζ) (hr' ζ))⟩
  have hb := price_pos P.odd.pos B.card
  have h₄ := ((hr.2 U (seed_local A _ hk.1 _ _) (seed_support A _ hk.2.1 hB _)
    _ (seed_carries A _ _ _ _ _ x hx) _ hb hseed.double).2 (E*M)
      (by positivity) _ he' ⟨r,hc,hr'⟩).smul p.1
  have h₅ : 0 ≤ T*E*price P.L B.card*M*d := by positivity
  have h₆ : 0 ≤ T*E*M*‖p.1‖ := by positivity
  by_cases hc' : B = center
  · let z := projectValue (P := P) (a := a) γ p.2
    obtain ⟨hz',hpr⟩ := hgain p.2 hl hw.2 (center_at (hc' ▸ hw.1)) d hd.le hp
    have hret : Mass A P.κ (V - principalUnit A J y a) (1/16) := by
      have h := hnext.add hr.1
      rw [sub_add_sub_cancel] at h
      exact h.increase (by norm_num)
    have hsum : Mass A P.κ (forward A J y γ K (Mesh.Quotient.exponent f) p.2 - z • V)
        (d/4 + T*(E*M)*d) := by
      have h := (((h₁.1.add hpr).sub (hret.smul z)).add h₂)
      refine (h.increase (by unfold z; linarith only [hz'])).congr ?_
      intro X φ hφ
      have hi := split_forward A J y hγ (hy.trans (by norm_num)) hk (hp.control hl)
        hB.1.1 hw.1 hj X φ hφ
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,z,V,f,hi]
      ring
    have heq : Volume.nextRegion P.L B = center := hc' ▸ next_center P.odd
    simp only [q,transfer,if_pos hc',heq,add_sub_cancel_left,bill]
    exact ⟨hz',((hsum.add h₄).increase (by
      change _ ≤ _ + (2*T*E + T*E*_) * M * _
      linarith only [h₅,h₆,show 0 ≤ T*E*M*d by positivity])).double⟩
  simp only [q,transfer,if_neg hc',zero_smul,sub_zero,add_zero,sub_self,norm_zero,bill]
  exact ⟨hd.le,((h₃.add h₄).increase (by
    change _ ≤ _ + (2*T*E + T*E*_) * M * _
    linarith only [h₅,h₆,show 0 ≤ T*E*M*d by positivity])).double⟩

end
end ConformalQFT.Lattice.Bridge
