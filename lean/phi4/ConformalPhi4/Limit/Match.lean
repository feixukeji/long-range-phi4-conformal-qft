import ConformalPhi4.Limit.JetIdentity

/-! 末端减去标量代表、取偶部以后，正好得到红外代价中使用的两个喷射。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ K R M : ℝ} {A : D.Dynamics P ε} {n m r : ℕ}
  {γ : ℕ → Measure Sm} {f : Test} {B : Finset Blk}

lemma center_at (x : Center A) : AtMark A 0 {origin 0} x.val := by
  have hi := (center_input x).2.1
  rw [show values (A.representative x) = x.val from Dynamics.rep_eq x] at hi
  exact hi

lemma projected_read [NeZero P.L] (room : MarkRoom A) (rt : JetRoom A)
    (he : P.A*ε ≤ P.cL) (hc : A.Critical g μ) (hg : 0 < g)
    (hw : AtMark A 0 B (Limit.run A g μ n (blocks r) f (offset A n f) m)) (ho : origin 0 ∈ B)
    (hx : r+1 ≤ m → ∃ x : Center A, reducedMark A g μ n r f m = x.val)
    (z : E3) :
    let k := Limit.run A g μ n (blocks r) f (offset A n f) m
    let u := rootDir D (euclid z)
    SmoothLines A k u → (∀ j, Summable (lastTerm A g μ (n+m) k u j)) →
    (lastRead A g μ (n+m) k u 1).re = rootRead A g μ (n+m) 1 z (reducedMark A g μ n r f m) ∧
    (lastRead A g μ (n+m) k u 2).re = rootRead A g μ (n+m) 2 z (reducedEven A g μ n r f m) := by
  intro k u h₁ h₂
  by_cases ht : m < r+1
  · rw [reducedEven,if_pos ht,reduced_before ht]
    exact ⟨last_as_read rt hc _ _ hw ho (j := 1) (by decide),
      last_as_read rt hc _ _ hw ho (j := 2) (by decide)⟩
  obtain ⟨x,hx⟩ := hx (le_of_not_gt ht)
  have hu (j : Fin 3) (hj : j ≠ 0) : lastRead A g μ (n+m) x.val u j =
      lastRead A g μ (n+m) k u j := by
    have hs := seed_jet room rt he hc hg (n+(r+1)) (m-(r+1)) z hj
    rw [show n + (r+1) + (m-(r+1)) = n+m by omega] at hs
    rw [← hx,reducedMark]
    exact read_sub_unit h₁ hs.1 (h₂ _) hs.2.1 hs.2.2 _
  rw [reducedEven,if_neg ht,hx,← hu 1 (by decide),← hu 2 (by decide)]
  have heq : part A 1 x.val = (symPart A x).val := by
    funext X φ; simp only [part,one_mul,even_eval]
  refine ⟨last_as_read rt hc _ _ (center_at x) (mem_singleton_self _) (j := 1) (by decide),?_⟩
  rw [← last_even rt hc (n+m) z (center_at x).2.2,heq]
  exact last_as_read rt hc _ _ (center_at (symPart A x)) (mem_singleton_self _) (j := 2) (by decide)

theorem root_match [NeZero P.L] (room : MarkRoom A) (rt : JetRoom A)
    (he : P.A*ε ≤ P.cL) (hc : A.Critical g μ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+m) q (γ q))
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (hs : SingleFormula D P ε)
    (h : DegreeSix γ (weightAt D (scalingDimension ε) g μ P.L n m f))
    (h₀ : DegreeSix γ (weightAt D (scalingDimension ε) g μ P.L n m 0))
    (hw : AtMark A 0 B (Limit.run A g μ n (blocks r) f (offset A n f) m)) (ho : origin 0 ∈ B)
    (hx : r+1 ≤ m → ∃ x : Center A, reducedMark A g μ n r f m = x.val)
    (z : E3) :
    bareJet D (scalingDimension ε) ((P.L:ℝ)^n) (lowerScale P.L n m) f
      (actual D (scalingDimension ε) g μ P.L n m γ f) z = rootJet A g μ n r f m z := by
  let k := Limit.run A g μ n (blocks r) f (offset A n f) m
  have hp : 0 < (Limit.terminal A g μ (n+m) k).re :=
    (Real.exp_pos _).trans_le (terminal_floor hs hc hg n m hf hr)
  have hn : Limit.terminal A g μ (n+m) k ≠ 0 := by
    intro e; rw [e,Complex.zero_re] at hp; exact lt_irrefl _ hp
  have hreal : RealMark A k := real_propagate hc _ _
    (fun X φ => real_unit hc n _ X _) _
  have ht := real_terminal hc (terminal_interface rt hc (n+m)) hw hreal
  obtain ⟨h1,h2,h3⟩ := jet_identity room rt he hc hg law hf.compact (encloses_blocks hr hf.1) h h₀ hn z
  obtain ⟨e₁,e₂⟩ := projected_read room rt he hc hg hw ho hx z h1 h2
  have H := congrArg Complex.re h3
  rw [Complex.ofReal_re,quotient_re ht,e₁,e₂] at H
  exact H

theorem Input.root_match (h : Input D P) (hm : MarkInput D P K) (hK : 0 ≤ K)
    (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4))
    (b₁ : Boosted P 27) (b₂ : Boosted P 81) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g μ : ℝ), A.Critical g μ → 0 < g →
    ∀ (n m : ℕ) (γ : ℕ → Measure Sm), (∀ q, D.Gaussian (scalingDimension ε) P.L (n+m) q (γ q)) →
    ∀ R M : ℝ, ∀ r : ℕ, R+2 ≤ (r:ℝ) → ∀ f : Test, BoundedTest R M f → ∀ z : E3,
      bareJet D (scalingDimension ε) ((P.L:ℝ)^n) (lowerScale P.L n m) f
        (actual D (scalingDimension ε) g μ P.L n m γ f) z = rootJet A g μ n r f m z := by
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), P.A*e ≤ P.cL := by
    exact eventually_nhdsWithin_of_eventually_nhds
      (((continuous_const.mul continuous_id : Continuous fun x : ℝ => P.A*x).tendsto 0).eventually_le_const
        (by simpa using P.clp))
  filter_upwards [markRoom_eventually b₁ b₂ D,jet_eventually b₁ D,ht,h.single,h.degreeSix,
    h.parity hm hK hl hw hw',hm.iteration,costs_small P 0 (d := 1) one_pos]
    with ε hmark hjet he hs hd hp hi hsmall
  intro A g μ hc hg n m γ law R M r hr f hf z
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  obtain ⟨k,hk,hk',_⟩ := shifted_unit hc hsmall.1 hsmall.2.1 n hf hr
  obtain ⟨v,hv,hv'⟩ := hi A g μ hc n _ k _ hk' ((encloses_blocks hr hf.1).located hf.compact) m
  have h₁ := hv'.2.1
  rw [hv,hk] at h₁
  have h₂ := origin_region P (show origin 0 ∈ blocks r from mem_blocks.mpr fun i => by simp) m
  have h₃ := hd A g μ hc hg n m γ law
  refine Limit.root_match (hmark A) (hjet A) he hc hg law hf hr hs (h₃ f hf.compact)
    (h₃ 0 HasCompactSupport.zero) h₁ h₂ ?_ z
  intro hle
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨_,_,ha⟩ := hp A R M hf.2.1 r hr
  obtain ⟨x,hx,_⟩ := ha g μ hc hg n f hf i
  exact ⟨x,(reduced_after i hx).1⟩

end
end ConformalPhi4.Limit
