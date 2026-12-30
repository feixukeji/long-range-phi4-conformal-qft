import ConformalPhi4.WardAutonomousBudget

/-! §3.1. A first uniform, two-norm bound for the full marked map on the autonomous orbit. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε p : ℝ}

private lemma extraction_cost {g c B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hc : 0 < c) (hb : 0 < B) :
    ENNReal.ofReal (B/(c*g⁻¹)) ≤ ENNReal.ofReal (B/c) := by
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hb.le hc
    (le_mul_of_one_le_right hc.le (one_le_inv₀ hg |>.mpr hg')))

private lemma choose_constant (K : ℝ≥0∞) (hK : K ≠ ⊤) {d : ℝ} (hd : 0 < d) :
    ∃ C > (0:ℝ), ∀ a b : ℝ≥0∞, ENNReal.ofReal d * a ≤ K * b → a ≤ ENNReal.ofReal C * b := by
  have hn := (ENNReal.ofReal_pos.mpr hd).ne'
  have ht : K / ENNReal.ofReal d ≠ ⊤ := ENNReal.div_ne_top hK hn
  obtain ⟨C,_,hC,_⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr ht)
  have h := (ENNReal.div_le_iff hn ENNReal.ofReal_ne_top).mp hC.le
  refine ⟨C, ENNReal.ofReal_pos.mp (zero_le.trans_lt hC),fun a b hab => ?_⟩
  by_contra! he
  have h₁ := ENNReal.mul_lt_mul_right hn ENNReal.ofReal_ne_top he
  rw [← mul_assoc, mul_comm (ENNReal.ofReal d)] at h₁
  exact (not_lt_of_ge (hab.trans (mul_le_mul_of_nonneg_right h zero_le))) h₁

/-- The marked coefficient has a canonical representative on every coarse polymer.
The estimate does not yet subtract the no-attachment term. -/
def MarkedBound (D : DCutoff) (P : Plan N) (p ε C : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → ∀ (k : ℕ) (y : Blk)
    (w : ∀ X, Activity A.S.rg.σ A.S.rg.hσ X),
    let h := A.S.rg.h
    let t := A.S.rg.t
    let f := globalFieldNorm P.L 0 0 h P.κ (fun X => w X)
    let z := globalZeroNorm P.L 0 0 t (fun X => w X)
    SupportedOnPolymers P.L 0 (fun X => w X) → (∀ X, y ∉ X → ∀ φ, w X φ = 0) →
    f ≠ ⊤ → z ≠ ⊤ →
    ∃ (K : ∀ X, Activity A.S.rg.σ A.S.rg.hσ X)
      (T : StepLine A.J.M P.odd (A.input g m k) K w y),
      (fun X => (K X).toFun) = A.bulkInput g m k ∧
      globalFieldNorm P.L 1 p h P.κ T.marked ≤ ENNReal.ofReal C * f ∧
      globalZeroNorm P.L 1 p t T.marked ≤ ENNReal.ofReal C *
        (z + ENNReal.ofReal (P.starCost * ε^(9/4:ℝ)) * f)

set_option maxHeartbeats 1500000 in
theorem marked_bound (D : DCutoff) (hp : P.atWeight p) (hq : P.atWeight (p+4)) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] 0, D.MarkedBound P p ε C := by
  obtain ⟨CL,hCL,cL,hcL,es,hes,er,_,e₁,he₁,h₁⟩ := hp
  obtain ⟨B,hB,b,hb,t₀,_,R,_,e₂,he₂,h₂⟩ := hq
  let d := min b (es/B) / 2
  have hd : 0 < d := by unfold d; positivity
  let r := ENNReal.ofReal d
  have hb' : r+r ≤ ENNReal.ofReal b := by
    unfold r; rw [← ENNReal.ofReal_add hd.le hd.le,show d+d = min b (es/B) from add_halves _]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have ht : ENNReal.ofReal B*(r+r) ≤ ENNReal.ofReal es := by
    unfold r; rw [← ENNReal.ofReal_add hd.le hd.le,show d+d = min b (es/B) from add_halves _,
      ← ENNReal.ofReal_mul hB.le,mul_comm]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hB).mp (min_le_right _ _))
  let v := ENNReal.ofReal B * (r+r)
  let a := ENNReal.ofReal P.K₀ * (v + ENNReal.ofReal (CL/cL))
  let K₀ := ENNReal.ofReal P.K₀
  have ha : a ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht,ENNReal.ofReal_ne_top⟩)
  have hK₀ : K₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨C,hC,hcoef⟩ := choose_constant ((a+a)*(1+K₀)) (ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ha,ha⟩) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hK₀⟩)) hd
  refine ⟨C,hC,?_⟩
  filter_upwards [costs_small P B hd,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₁),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₂)] with ε he hε₁ hε₂
  intro A g m H k y w h t f z hw hy hf hz
  obtain ⟨K,hK,⟨T⟩⟩ := H.step_line he.1 k w hw hf hy
  refine ⟨K,T,hK,?_⟩
  have hε := A.S.small.range.1
  obtain ⟨L₁,S₁⟩ := h₁ ε ⟨hε,hε₁⟩ _ A.S.range A.J.D A.J.M
  obtain ⟨L₂,S₂⟩ := h₂ ε ⟨hε,hε₂⟩ _ A.S.range A.J.D A.J.M
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  have hi := H.input_bounds he.1 k
  rw [← hK] at hi
  have hn := H.cost_le he.1 k he.2.1 he.2.2 hK w
  obtain ⟨hF,hZ⟩ := T.coefficient_bounds L₁ S₁ L₂ S₂ P.κp.le A.alpha_nonneg
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (H.adm k) (H.couplings he.1 k)
    hs hw hb' ht hn.1 hn.2
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hi.1)
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hi.2)
    hf hz
  have hcost (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) :
      K₀ * (v + ENNReal.ofReal (CL/(cL*x⁻¹))) ≤ a :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (extraction_cost hx hx' hcL hCL)) zero_le
  have hle := A.S.range.2.trans he.1
  constructor
  · apply hcoef
    have hu := hcost _ A.S.pos hle
    exact hF.trans (mul_le_mul_of_nonneg_right ((add_le_add hu hu).trans
      (le_mul_of_one_le_right zero_le le_self_add)) zero_le)
  · apply hcoef
    have hu := hcost _ (pow_pos A.S.pos 2) (pow_le_one₀ A.S.pos.le hle)
    refine hZ.trans ?_
    rw [mul_assoc (a+a)]
    exact mul_le_mul (add_le_add hu hu) (mul_le_mul le_add_self (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal A.S.ratio) zero_le))
      zero_le zero_le) zero_le zero_le


/-- Joint choice of critical trajectories, torus laws and full marked estimates. -/
theorem markedFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ) (L₀ : ℕ), 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.atWeight 10 ∧ P.atWeight (10+4) ∧
        ∃ C > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
          P.A*ε ≤ 1 ∧ D.MarkedBound P 10 ε C ∧
          ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
            0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
              ∀ n m q, ∃! ν, D.IsCut (scalingDimension ε) g (μc g) L n m q ν := by
  obtain ⟨ρ,N,L₀,h₀,h⟩ := criticalFamily_of_BMS H hD
  refine ⟨ρ,N,L₀,h₀,fun L hL ho => ?_⟩
  obtain ⟨P,hP,hp,hq,e,he,hc⟩ := h L hL ho
  obtain ⟨C,hC,hb⟩ := D.marked_bound hp hq
  obtain ⟨b,hb',ha⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hb
  refine ⟨P,hP,hp,hq,C,hC,min e b,lt_min he hb',fun ε hε => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hε.2
  have ht := hc ε ⟨hε.1,h₁⟩
  exact ⟨ht.1,ha ⟨hε.1,h₂⟩,ht.2⟩

end
end ConformalPhi4.Flow.FC.DCutoff
