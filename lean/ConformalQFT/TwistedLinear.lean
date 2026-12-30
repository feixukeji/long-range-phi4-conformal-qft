import ConformalQFT.TwistedReady
import ConformalQFT.TwistBring

/-! Uniform bounds for the actual linear response, including the
interaction error. The two discounts depend only on the chosen block
size. No smallness restriction is imposed on the source. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (RootBound Supported Local Activities At Pol fluctBudget fluctCost smallCost diskRate)
open scoped SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance Shell.fluctuation meshPotential
  Volume.lifted FSp.clos Dg BMS.Order.Readout.count Volume.fluctCost Volume.fluctBudget
  Volume.smallCost torus forward direct principalUnit singleUnit JetMass

def responseBounds {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ) {a : ℕ} [NeZero a] (ha : Odd a)
    (δ T : ℝ) :=
  let s := S.stage g k
  ∀ W : Activities (a*S.L), Local W → Supported W → ∀ i, At i W →
  ∀ b > (0:ℝ), JetMass S.L s.h (2*S.κ) W b →
  ∀ ρ ≥ (0:ℝ), ∀ j : Sm → ℂ, Measurable j →
  (∃ r, Volume.CubeBound (shell hs S k ha) r ∧ ∀ ζ, ‖j ζ‖ ≤ ρ*r ζ) →
  JetMass S.L (2*s.h) S.κ (forward hs S g m k ha j W - direct hs S g m k ha j W) (δ*T*ρ*b) ∧
  JetMass S.L (2*s.h) S.κ (direct hs S g m k ha j W) (T*ρ*b) ∧
  JetMass S.L (2*s.h) S.κ (forward hs S g m k ha j W) (T*ρ*b)

lemma linear_at {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {S : System} [NeZero S.L] {g m : ℝ} {k : ℕ} {a : ℕ} [NeZero a] (ha : Odd a)
    (hl : 65536 ≤ S.L) (hsize : 29 ≤ a) {θ δ R : ℝ}
    (hθ : θ ∈ Ioc (0:ℝ) 1) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hsum : 27*(fluctBudget S.L ((S.L:ℝ)^5) 12 θ (2*θ) (2*θ) 1 +
      2*smallCost S.L ((S.L:ℝ)^5) θ) ≤ 1)
    (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (Volume.offset z)) (S.P k) (S.P k))
    (hu : S.Tuned g m) (hR : 1 < R) (hdisk : diskRate R ≤ δ*θ)
    (hzero : ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm S.L l, localZero S g m k W l‖ ≤ δ/2) :
    let s := S.stage g k
    0 < s.h →
    Counterterm.Stable (hσ := (by decide : 2 ≤ 6))
      10 (depth S k*S.L) S.L false s.h S.κ R (coupling S g m k) (scaledMass S g m k)
      (C S (k+1) 0) (counter S g m k) →
    (∀ ρ ≥ (0:ℝ), ∀ w : Pol (a*S.L) ℝ, (∀ Y, 0 ≤ w Y) →
      (∀ Y, JetBd s.h S.κ Y (torus hs S g m k (ha.mul S.odd) Y) (δ*w Y)) →
      ∀ W : Activities (a*S.L), Local W → Supported W → ∀ i, At i W →
      (∀ Y, JetBd s.h (2*S.κ) Y (W Y) (w Y)) →
      ∀ j : Sm → ℂ, Measurable j →
      (∃ r, Volume.CubeBound (shell hs S k ha) r ∧ ∀ ζ, ‖j ζ‖ ≤ ρ*r ζ) →
      ∀ X, let v := fluctCost a S.L 12 θ w X
      JetBd s.h S.κ X (ordinary hs S g m k ha X) (δ*v) ∧
      JetBd s.h S.κ X (response hs S g m k ha j W X) (ρ*v) ∧
      JetBd s.h S.κ X (response hs S g m k ha j W X - direct hs S g m k ha j W X) (δ*ρ*v)) →
    ∀ u : Pol (a*S.L) ℝ, Supported u → RootBound ((S.L:ℝ)^5) u (δ*θ) →
    (∀ Y, JetBd s.h S.κ Y (torus hs S g m k (ha.mul S.odd) Y) (u Y)) →
    responseBounds hs S g m k ha δ (rate θ) := by
  intro s hh hstable hb u hus hur huj
  unfold responseBounds
  intro _ W hwl hws i hi b hb' hwm ρ hρ j hj he'
  obtain ⟨w,hws',hwr,huj',hwj⟩ := share hδ.1 hθ.1 hb' hus hur huj hws hwm
  obtain ⟨hZ,hZ',hZi,hJ,hJ',hforward,hdirect⟩ :=
    normalize hs (S := S) (k := k) (ha := ha) (g := g) (m := m) hθ.1 hb' hwl hws hi hj he'
  have hρ' : 0 ≤ b/θ*ρ := by have := hθ.1; positivity
  have hb₁ := hb _ hρ' w hwr.nonneg huj' _ hZ hZ' i hZi hwj _ hJ hJ'
  have hnw (X) : 0 ≤ fluctCost a S.L 12 θ w X := by
    unfold fluctCost
    refine ActBound.nact_nonneg ?_ X
    rintro (Y|y)
    · exact mul_nonneg (by positivity) (hwr.nonneg Y)
    exact mul_nonneg (by norm_num) hθ.1.le
  have hb₂ := extract_linear hs k ha hsize ht hu hh hδ hρ' hR hθ.1.le hdisk hstable hzero
    hZi _ hnw hb₁
  have htot := sum_cost hsize S.odd hl hθ.1 hsum hws' hwr
  have hout := join_cost hs hθ.1 hb' hZi hδ hρ htot hb₂
  dsimp only at hout
  rw [hforward,hdirect] at hout
  exact hout

theorem uniform_linear {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) {A : ℝ} (hA : 1 ≤ A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ),
    ∀ L : ℕ, 65536 ≤ L → ∀ ho : Odd L, ∃ θ ∈ Ioc (0:ℝ) 1, ∃ δ ∈ Ioc (0:ℝ) 1,
    δ*rate θ ≤ 1/16 ∧ δ*θ*price L 1 + ((L:ℝ)^5)*(2^9*(10*δ)) ≤ 1/16 ∧
    ∃ x₀ > (0:ℝ), ∀ {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (c : ℝ), c ≤ c₀ →
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    (∀ j, CovBound (depth S j) A (C S j)) → ∀ g m, S.Tuned g m → ∀ k,
    let s := S.stage g k
    scales S g k A → inStage S g m k A → s.x ≤ x₀ →
    ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
    (∀ φ, twistedField a φ → (slice S g m k a φ).coarse = weights S g m (k+1) a φ) →
    JetMass L (2*s.h) κ (singleUnit S g m (k+1) a - principalUnit S g m k a)
      (((L:ℝ)^5) * (2^9*(10*δ))) ∧
    ∀ u : Pol (a*S.L) ℝ, Supported u → RootBound ((L:ℝ)^5) u (δ*θ) →
    (∀ Y, JetBd s.h κ Y (torus hs S g m k (ha.mul S.odd) Y) (u Y)) →
    responseBounds hs S g m k ha δ (rate θ) := by
  obtain ⟨κ₁,hκ₁,hbring⟩ := bring hs hr hB hF hn hA
  obtain ⟨κ₂,hκ₂,hread⟩ := readout_uniform hs hr hB hF hn hA
  refine ⟨min κ₁ κ₂,lt_min hκ₁ hκ₂,fun κ hk => ?_⟩
  obtain ⟨c₀,hc₀,h₁⟩ := hbring κ ⟨hk.1,hk.2.trans (min_le_left ..)⟩
  obtain ⟨T,hT,h₂⟩ := hread κ ⟨hk.1,hk.2.trans (min_le_right ..)⟩
  refine ⟨c₀,hc₀,fun L hl ho => ?_⟩
  have hL : 180 ≤ L := by omega
  obtain ⟨P,_,x₁,hx₁,hb⟩ := h₁ L hL ho
  obtain ⟨R,hR,x₂,hx₂,hst⟩ := stability_uniform hA hT hk.1 L
  obtain ⟨θ,hθ,δ,hδ,hsum,hd,hd'⟩ := parameters L
  obtain ⟨x₃,hx₃,hx⟩ := shrink_window hθ.1 hδ.1 hR 0 P (BMS.Order.Interpolation.vacuumCost L A T)
  refine ⟨θ,hθ,δ,hδ,hd,hd',min x₁ (min x₂ x₃),lt_min hx₁ (lt_min hx₂ hx₃),?_⟩
  intro ε he c hcc S _ hc g m hu k s h hbox hsmall a _ ha hsize hcoarse
  obtain ⟨hl₁,hl'⟩ := le_min_iff.mp hsmall
  obtain ⟨hl₂,hl₃⟩ := le_min_iff.mp hl'
  have hprobe := h₂ ho he c hc g m k h hbox
  have hstable := (hst S rfl rfl hc g m k h hbox hl₂ hprobe).1
  obtain ⟨hR',hdisk,hv,_,hp⟩ := hx _ ⟨h.dp,hl₃⟩
  have hzero := vacuum_width hA hT h hbox hc hprobe hv
  have ht (z : Site) : MeasurePreserving (shiftSmooth (Volume.offset z)) (S.P k) (S.P k) :=
    noise_shift hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k z
  have hdisk' := hdisk.trans (mul_le_of_le_one_right hδ.1.le hθ.2)
  refine ⟨single_change k hsize ht hu h.hp hδ hR' hdisk' hstable hzero hcoarse,?_⟩
  exact linear_at hs ha hl hsize hθ hδ hsum ht hu hR' hdisk hzero h.hp hstable
    (fun ρ hρ => hb he c hcc hc g m hu k h hbox hl₁ ha hsize δ hδ ρ hρ θ hθ.1.le hp)

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
