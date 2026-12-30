import ConformalQFT.BridgeResponseProduct
import ConformalQFT.TwistBringTerm
import ConformalQFT.TwistBringAnchor

/-! Each marked product has one noise weight. Apartness ensures that
only one polymer can use the larger activity at the chosen site. -/
namespace ConformalQFT.Lattice.Bridge.Response
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN
open Cluster Polymer Extraction Reblock
open Volume (Adj JetBd Pol Activities Local At children parent CubeBound pCost pCost_pos)
open DCutoff (periodicSet)
open Mesh.Quotient.Marks (Family objects fee footprint selectAt hitWeight anchorFee
  select_local anchorFee_nn hit_meas hit_le ordinary_cost response_cost)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
attribute [local instance high] siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a] [NeZero P.L]
  (h : A.S.rg.Adm (A.S.rg.input y)) (he : P.A*ε ≤ 1) {γ : Measure Sm} (law : GoodLaw A J a γ)
  {V W : Activities (a*P.L)} {w u : Pol (a*P.L) ℝ} {q p δ t T : ℝ} {r : Sm → ℝ}

def integrand (V : Activities (a*P.L)) (j : Family (a*P.L) → Sm → ℂ)
    (C : Family (a*P.L)) (φ ζ : Sm) :=
  j C ζ * factors A J y V C φ ζ

def contribution (γ : Measure Sm) (V : Activities (a*P.L)) (j : Family (a*P.L) → Sm → ℂ)
    (φ : Sm) (C : Family (a*P.L)) :=
  if Ok Adj C then
    (∫ ζ, integrand A J y V j C φ ζ ∂γ) *
      ∏ i ∈ children P.L (footprint a P.L C) \ occ C, (portion A J y a φ).v i
  else 0

lemma contribution_zero (γ : Measure Sm) (V : Activities (a*P.L)) (j : Family (a*P.L) → Sm → ℂ)
    (C : Family (a*P.L)) (_ : C ⊆ objects _) (hn : ¬ Ok Adj C) (φ : Sm) :
    contribution A J y γ V j φ C = 0 := if_neg hn

include h he law in
theorem term_bound {C : Family (a*P.L)} {j : Family (a*P.L) → Sm → ℂ}
    (hq : pCost A ≤ q) (hr : CubeBound γ r)
    (hm : Local V) (hv : ∀ Y, JetBd A.S.rg.h (2*P.κ) Y (V Y) (u Y)) (hu : ∀ Y, 0 ≤ u Y)
    (hj : Measurable (j C)) (ht : 0 ≤ t) (hj' : ∀ ζ, ‖j C ζ‖ ≤ t*r ζ) (ho : Ok Adj C)
    (hc : C ⊆ objects _) (hd : C.Nonempty) (hp : 0 ≤ p) (hn : ∀ Y, 0 ≤ w Y) (hT : 0 ≤ T)
    (hcst : (∏ Y ∈ C.toLeft, u Y) * q^C.toRight.card * t ≤
      (∏ Y ∈ C.toLeft, w Y) * p^C.toRight.card * T) :
    (∀ ψ ∈ periodicSet a, Integrable (integrand A J y V j C ψ) γ) ∧
    JetBd A.S.rg.h P.κ (footprint a P.L C) (fun φ => contribution A J y γ V j φ C)
      (T * ∏ z ∈ C, fee p w z) := by
  have hs : occ C ⊆ children P.L (footprint a P.L C) :=
    fun _ hx => Volume.mem_child_chart.mpr (mem_supp_cl hx)
  have hq' := (pCost_pos A).le.trans hq
  have hn' := mul_nonneg (prod_nonneg (s := C.toLeft) fun Y _ => hu Y) (pow_nonneg hq' C.toRight.card)
  have ha := average A J law hs hr (integrand A J y V j C)
    (fun φ => hj.mul (factors_meas A J y hm C φ)) (mul_nonneg hn' ht) (by
      intro φ hφ f hf ζ hz
      obtain ⟨hd,ht⟩ := occupied A J y h hq hv hu ho hs φ hφ f hf ζ hz
      refine ⟨contDiff_const.mul hd,?_⟩
      unfold integrand
      rw [Jn_smul]
      exact (mul_le_mul (hj' ζ) ht (Jn_nonneg ..) ((norm_nonneg _).trans (hj' ζ))).trans_eq (by ring))
  refine ⟨ha.1,JetBd.mono ?_ (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcst (by positivity)) (by positivity))
    (Volume.marked_cost (parent a P.L) C hc hd hn hp hT))⟩
  intro φ hφ f hdir
  obtain ⟨hd₁,ht₁⟩ := ha.2 φ hφ f hdir
  obtain ⟨hd₂,ht₂⟩ := uncovered A J y h he hφ hdir (children P.L (footprint a P.L C) \ occ C)
    (fun _ hi => Volume.mem_child_chart.mp (mem_sdiff.mp hi).1)
  simp only [contribution,if_pos ho]
  refine ⟨hd₁.mul hd₂,(Jn_mul_le hd₁ hd₂ 0).trans ?_⟩
  exact (mul_le_mul ht₁ ht₂ (Jn_nonneg ..) ((Jn_nonneg ..).trans ht₁)).trans_eq (mul_right_comm ..)

include h he law in
theorem family_bounds {j : Sm → ℂ} (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hp : 0 ≤ p)
    (hq : pCost A ≤ δ*p) (hn : ∀ Y, 0 ≤ w Y)
    (hm : Local V) (hv : ∀ Y, JetBd A.S.rg.h P.κ Y (V Y) (δ*w Y))
    (i : Volume.Site (a*P.L)) (hl : Local W)
    (hw : ∀ Y, JetBd A.S.rg.h (2*P.κ) Y (W Y) (w Y))
    (ht : 0 ≤ t) (hr : CubeBound γ r) (hj : Measurable j) (hj' : ∀ ζ, ‖j ζ‖ ≤ t*r ζ)
    (C : Family (a*P.L)) (hc : C ⊆ objects _) (ho : Ok Adj C) (hd : C.Nonempty) :
    (∀ φ ∈ periodicSet a, Integrable (integrand A J y V 1 C φ) γ ∧
      Integrable (integrand A J y (selectAt i V W) (hitWeight i j) C φ) γ) ∧
    JetBd A.S.rg.h P.κ (footprint a P.L C) (fun φ => contribution A J y γ V 1 φ C)
      (δ * ∏ z ∈ C, fee p w z) ∧
    JetBd A.S.rg.h P.κ (footprint a P.L C)
      (fun φ => contribution A J y γ (selectAt i V W) (hitWeight i j) φ C)
      (δ^(C.card-1)*t * ∏ z ∈ C, fee p w z) := by
  have dbl (Y) := (hv Y).enlarge (mul_nonneg hδ.1.le (hn Y)) (by linarith [P.κp] : P.κ ≤ 2*P.κ)
  have sel (Y) : JetBd A.S.rg.h (2*P.κ) Y (selectAt i V W Y) (anchorFee i δ w Y) := by
    by_cases hi : i ∈ Y
    · rw [selectAt,anchorFee,Volume.atCost,if_pos hi,if_pos hi,inv_mul_cancel_left₀ hδ.1.ne']
      exact hw Y
    rw [selectAt,anchorFee,Volume.atCost,if_neg hi,if_neg hi,one_mul]
    exact dbl Y
  have hj₀ (ζ) : ‖(1:ℂ)‖ ≤ 1*r ζ := by rw [norm_one,one_mul]; exact hr.lower ζ
  obtain ⟨hi₀,h₀⟩ := term_bound A J y h he law (C := C) (j := 1) hq hr hm dbl
    (fun Y => mul_nonneg hδ.1.le (hn Y)) measurable_const zero_le_one hj₀ ho hc hd hp hn hδ.1.le
    (ordinary_cost hδ hp hn hd)
  obtain ⟨hi₁,h₁⟩ := term_bound A J y h he law (C := C) (j := hitWeight i j) hq hr
    (select_local i hm hl) sel (anchorFee_nn i hδ.1 hn)
    (hit_meas i hj C) ht (hit_le i hj' C) ho hc hd hp hn
    (mul_nonneg (pow_nonneg hδ.1.le _) ht) (response_cost hδ ht hp hn i ho hd)
  exact ⟨fun φ hφ => ⟨hi₀ φ hφ,hi₁ φ hφ⟩,h₀,h₁⟩

end
end ConformalQFT.Lattice.Bridge.Response
