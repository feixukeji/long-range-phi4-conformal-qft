import ConformalQFT.TwistedBase

/-! Apply the shell and terminal inequalities to the actual mesh laws.
The terminal estimate uses twice the background regulator coefficient. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Activities Local Supported At RootBound Pol reg)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6800
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance Shell.fluctuation meshPotential
  JetMass torus seed weights gas forward transfer principal principalUnit singleUnit Dg

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {q L : ℕ} [NeZero q]
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hK : ∀ t, K (-t) = K t)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c g m θ δ η G A : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (ho : Odd L)
    (hl : 65536 ≤ L)
    (hk : κ ∈ Ioc 0 ((mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose / 81))
    (hc : κ ∈ Ioc 0 (potential_update hs hK hr hB hF hn 10 6 (by decide) (by decide) (by decide)).choose)

include hl hk hc in
lemma identities (hη : 0 < η) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    S.Tuned g m → (∀ k, 0 < (S.stage g k).h) → Coordinates S g m (min 1 η) →
    Background hs S g m δ θ η → SeedBound hs S g m →
    GasIdentity hs S g m ∧ ValueIdentity hs S g m := by
  intro S _ ht hh hbase hu hseed
  have hL : 43 ≤ L := by omega
  have hgm (k) : (S.run g m k).g.re ∈ Ioc (0:ℝ) 1 ∧
      |(S.run g m k).m.re| ≤ (S.run g m k).g.re := by
    obtain ⟨_,_,_,hg,hm⟩ := hbase k
    exact ⟨⟨hg.1,hg.2.trans (min_le_left ..)⟩,hm⟩
  constructor
  · intro k a _ ha ha' φ hp
    have hv := hu k (ha.mul S.odd) (ha'.trans (Nat.le_mul_of_pos_right _ S.odd.pos))
    exact integrate_gas hs hK hr hB hF hn he ha ho hL ha' hk hc k ht hp (hgm k).1 (hgm k).2
      hη.le (hh k) (torus_local S g m k hs _) hv.2.1
  intro k a _ ha ha' φ hp D j M hD hj
  have hb := ha'.trans (Nat.le_mul_of_pos_right _ S.odd.pos)
  have hv := hu k (ha.mul S.odd) hb
  have ht' := torus_local S g m k hs (ha.mul S.odd)
  exact value_step hs hK hr hB hF hn he ha ho hL ha' hk hc k ht hp (hgm k).1 (hgm k).2
    hη.le (hh k) hD.1.1 hj ht' hv.2.1
    (control (unshifted hs hseed k _ hb D) S.odd.pos (hh _).le (seed_local hs ht' _ _))

include hl hk in
theorem step_bounds (hθ : θ ∈ Ioc (0:ℝ) 1) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hfee : δ*rate θ ≤ 1/16)
    (hunit : δ*θ*price L 1 + ((L:ℝ)^5)*(2^9*(10*δ)) ≤ 1/16) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    (∀ k, (S.stage g k).Range G) → Background hs S g m δ θ η → SeedBound hs S g m →
    (∀ k, let s := S.stage g k
      ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
        JetMass L (2*s.h) κ (singleUnit S g m (k+1) a - principalUnit S g m k a)
          (((L:ℝ)^5) * (2^9*(10*δ))) ∧
        (∀ u : Pol (a*S.L) ℝ, Supported u → RootBound ((L:ℝ)^5) u (δ*θ) →
          (∀ Y, JetBd s.h κ Y (torus hs S g m k (ha.mul S.odd) Y) (u Y)) →
          responseBounds hs S g m k ha δ (rate θ))) →
    (∀ k, let s := S.stage g k
      ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a → ∀ W : Activities (a*S.L),
        Local W → Supported W → At 0 W → ∀ b ≥ (0:ℝ), JetMass L s.h (2*κ) W b →
        ‖projectValue hs S k ha W‖ ≤ b ∧
        JetMass L (2*s.h) κ
          (principal hs S g m k ha W - projectValue hs S k ha W • principalUnit S g m k a) (b/8)) →
    ∀ M ≥ (0:ℝ), ∃ T > (0:ℝ), ∃ A ≥ (0:ℝ), StepBound hs S g m T A M := by
  intro S _ hstage hu hseed hlin hgain M _
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  obtain ⟨V,hV,hvar⟩ := source_variance hs hr hB hF hn
  have ht := rate_pos' hθ.1
  have hκ : 0 < S.κ := hk.1
  refine ⟨_,ht,_,(expCost_pos V M).le,?_⟩
  intro k a _ ha ha' D j t hD hj hm p hloc hsup hcar d hd hw
  have hb := ha'.trans (Nat.le_mul_of_pos_right _ S.odd.pos)
  obtain ⟨h₁,h₂⟩ := hlin k ha ha'
  obtain ⟨_,_,u,hus,hur,huj⟩ := hu k (ha.mul S.odd) hb
  obtain ⟨hv,_,_,_,hv',hv''⟩ := hu (k+1) ha ha'
  have hh : (S.stage g (k+1)).h ≤ 2*(S.stage g k).h := by
    rw [S.successor]; exact next_radius (hstage k)
  have hrest := restore hs (S := S) (g := g) (m := m) (k := k) (ha := ha)
    hδ hθ hunit hκ.le hh h₁ hv hv' hv''
  have hL : 43 ≤ L := by omega
  have hsize : 3 ≤ a := by omega
  have hvj := hvar _ (power_interval he) ho hL ha hsize k hj
  have hpay := pay hs (S := S) (g := g) (m := m) (k := k) (ha := ha) (R := M)
    (show 1 < S.L by change 1 < L; omega)
    (hstage k).hpos ht hδ hfee hh (h₂ u hus hur huj)
    (fun _ hp => reg_int hs hr hB hF hn he ha ho hL hsize k hk hp) hrest hD hj hV.le hm hvj
    (unshifted hs hseed k (ha.mul S.odd) hb D) (p := p) hloc hsup hcar hd hw
    (fun h0 => hgain k ha ha' _ hloc hsup h0 d hd.le hw)
  exact ⟨hpay.1,reduce hpay.2 le_rfl (by linarith only [hκ])⟩

include hr in
theorem terminal_range (hq : Odd q) (hsize : 29 ≤ q) (F : 𝓢(ℝ,ℝ)) (hA : 1 ≤ A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ η > (0:ℝ),
    ∀ (S : System) [NeZero S.L], S.κ = κ → S.F = F → S.ε ∈ Ioc (0:ℝ) (1/5) →
    (∀ j, CovBound (depth S j) A (C S j)) → ∀ g m, S.Tuned g m →
    Coordinates S g m (min 1 η) → ∀ δ θ, Background hs S g m δ θ η →
    ∀ M ≥ (0:ℝ), ∃ R > (0:ℝ), FinalBound hs S g m hq M R := by
  obtain ⟨κ₀,h₀,h⟩ := last_value hs hr F hq
  refine ⟨κ₀/2,half_pos h₀,fun κ hκ => ?_⟩
  obtain ⟨η,hη,ht⟩ := h (2*κ) ⟨by linarith [hκ.1],by linarith [hκ.2]⟩ A hA
  refine ⟨η,hη,?_⟩
  intro S _ hk' hF' he' hcov g m hu hv δ θ hbg M hM
  obtain ⟨R,hR,hend⟩ := ht M hM
  refine ⟨R,hR,fun k => ?_⟩
  obtain ⟨_,_,_,hg,hm⟩ := hv k
  have hk'' : 0 ≤ S.κ := hk'.symm ▸ hκ.1.le
  have hsize' := large_size (hbg k hq hsize).2.1 hk'' hη.le
  rw [hk'] at hsize'
  have hlast := hend S hF' (power_interval he') g m hu k
    ⟨hg.1,hg.2.trans (min_le_right ..)⟩ hm (hcov k 0).1 hsize'
  rw [← hk',← hF'] at hlast
  exact hlast

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
