import ConformalQFT.BridgeResponseSplit
import ConformalQFT.BridgeResponseFamily

/-! The periodic B9 estimate. The single-polymer term is kept with
its original source weight. Every other surviving term has a factor δ. -/
namespace ConformalQFT.Lattice.Bridge.Response
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Cluster Polymer Extraction Reblock
open Volume (Adj At Local Supported parent Activities Pol JetBd CubeBound pCost fluctCost)
open Mesh.Quotient.Marks (Family objects footprint selectAt hitWeight fee fee_nn)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
attribute [local instance high] siteEq

variable {a : ℕ} [NeZero a] {δ p t : ℝ}

lemma sums {L : ℕ} [NeZero L] {w : Pol (a*L) ℝ} {h κ : ℝ}
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (ht : 0 ≤ t) (hp : 0 ≤ p) (hn : ∀ Y, 0 ≤ w Y)
    (G : Sm → Family (a*L) → ℂ)
    (hz : ∀ C ⊆ objects (a*L), ¬ Ok Adj C → ∀ φ, G φ C = 0)
    (hj : ∀ C ⊆ objects (a*L), Ok Adj C → C.Nonempty →
      JetBd h κ (footprint a L C) (fun φ => G φ C)
        (δ^(C.card-1)*t * ∏ z ∈ C, fee p w z)) (X : Finset (Volume.Site a)) :
    let F := fun φ => Extraction.act Adj (cl (parent a L)) (objects _) (G φ) X
    JetBd h κ X F (t*fluctCost a L 12 p w X) ∧
    JetBd h κ X (fun φ => F φ - Mesh.Quotient.Marks.first (cl (parent a L)) (objects _) (G φ) X)
      (δ*t*fluctCost a L 12 p w X) := by
  have hw := fee_nn hp hn
  constructor
  · refine sum_bound (w := fee p w) hz fun C hc ho hd => JetBd.mono (hj C hc ho hd) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left ht (pow_le_one₀ hδ.1.le hδ.2)) (prod_nonneg fun z _ => hw z)
  refine tail_bound (mul_nonneg hδ.1.le ht) hw hz fun C hc ho hd =>
    JetBd.mono (hj C hc ho (card_pos.mp (by omega))) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_of_le_one hδ.1.le hδ.2 (by omega)) ht)
    (prod_nonneg fun z _ => hw z)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) [NeZero P.L]
  {γ : Measure Sm} {V W : Activities (a*P.L)} {w : Pol (a*P.L) ℝ} {i : Volume.Site (a*P.L)}
  {r : Sm → ℝ} {j : Sm → ℂ}

def change (γ : Measure Sm) (V : Activities (a*P.L)) (j : Sm → ℂ)
    (W : Activities (a*P.L)) : Activities a :=
  fun X φ => marked A J y γ V j W φ X - plain A J y γ V φ X

theorem b9 (h : A.S.rg.Adm (A.S.rg.input y)) (he : P.A*ε ≤ 1) (law : GoodLaw A J a γ)
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hp : 0 ≤ p) (hq : pCost A ≤ δ*p)
    (hn : ∀ Y, 0 ≤ w Y) (hm : Local V) (hv : ∀ Y, JetBd A.S.rg.h P.κ Y (V Y) (δ*w Y))
    (hl : Local W) (hs : Supported W) (hi : At i W)
    (hw : ∀ Y, JetBd A.S.rg.h (2*P.κ) Y (W Y) (w Y))
    (ht : 0 ≤ t) (hr : CubeBound γ r) (hj : Measurable j) (hj' : ∀ ζ, ‖j ζ‖ ≤ t*r ζ)
    (X : Finset (Volume.Site a)) :
    let v := fluctCost a P.L 12 p w X
    JetBd A.S.rg.h P.κ X (fun φ => plain A J y γ V φ X) (δ*v) ∧
    JetBd A.S.rg.h P.κ X (change A J y γ V j W X) (t*v) ∧
    JetBd A.S.rg.h P.κ X (change A J y γ V j W X - direct A J y γ j W X) (δ*t*v) := by
  let F := contribution A J y γ V 1
  let G := contribution A J y γ (selectAt i V W) (hitWeight i j)
  have hC := family_bounds A J y h he law hδ hp hq hn hm hv i hl hw ht hr hj hj'
  have hz := contribution_zero A J y γ V 1
  have ho : JetBd A.S.rg.h P.κ X (fun φ => Extraction.act Adj (cl (parent a P.L)) (objects _) (F φ) X)
      (δ*fluctCost a P.L 12 p w X) :=
    sum_bound (w := fee p w) hz fun C hc ok hd => (hC C hc ok hd).2.1
  obtain ⟨h₁,h₂⟩ := sums hδ ht hp hn G (contribution_zero A J y γ _ _)
    (fun C hc ok hd => (hC C hc ok hd).2.2) X
  have heq (φ : Sm) (hφ : φ ∈ DCutoff.periodicSet a) :
      Extraction.act Adj (cl (parent a P.L)) (objects _) (G φ) X =
        change A J y γ V j W X φ :=
    marked_sum A J y γ V hi j φ (fun C hc ok hd => (hC C hc ok hd).1 φ hφ) X
  refine ⟨ho.congr (fun φ _ => plain_sum A J y γ V φ X),h₁.congr heq,h₂.congr ?_⟩
  intro φ hφ
  exact congrArg₂ (· - ·) (heq φ hφ) (first_direct A J y γ V hi j φ hs X)

end
end ConformalQFT.Lattice.Bridge.Response
