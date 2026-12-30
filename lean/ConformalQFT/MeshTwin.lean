import ConformalQFT.MeshDomain
import ConformalPhi4.BMS.CubicBounds

/-! Removing the remainder changes the polymer factor by exactly a cubic
term. Interpolation at four fixed parameters gives a common majorant on
the unit disk for each of the two paths. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
  BMS.Order.Interpolation BMS.Order.Interpolation.Cubic
open scoped ENNReal
open private BMS.Order.Line.joint_majorant from ConformalPhi4.BMS.AnalyticProduct

variable {n L σ M : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {h κ α b d : ℝ}
  {C : Site → ℝ} {u : Input σ hσ}

def Admits (n M L : ℕ) (h κ α : ℝ) (C : Site → ℝ) (b : ℝ) (u : Input σ hσ) : Prop :=
  ∀ z : ℂ, ∃ U : ∀ X, BMS.Order.DoubleActivity n σ hσ X,
    ∃ V : ∀ l : Blk, BMS.Order.DoubleActivity n σ hσ {l},
      Represents M L C b u z U V ∧ BMS.Order.Fluct.Admissible L h κ α U V

noncomputable def inserted (ho : Odd L) (d : ℝ) (u : Input σ hσ) (φ : BMS.Field σ hσ Z)
    (X : Finset Blk) (ζ : Sm) : ℂ :=
  if hx : ∀ x ∈ X, up (L := L) x ∈ Z then
    u.R X (restrictSmooth σ hσ X ζ + shrinkField ho d hx φ)
  else 0

/-- At a single parameter, the finite joint norm bounds the value for
a fixed background field by a multiple of the fluctuation regulator. -/
private lemma node_dom {X : Finset Blk} (hk : 0 < κ) (hh : 0 < h)
    {f : BMS.Field σ hσ X → BMS.Field σ hσ X → ℂ} (ψ : BMS.Field σ hσ X)
    (hmeas : Measurable (fun ζ : Sm => f (restrictSmooth σ hσ X ζ) ψ))
    (hfin : BMS.Order.jointNorm n h κ α f ≠ ⊤) :
    Dom (regulator σ hσ κ α X) (fun _ ζ => f (restrictSmooth σ hσ X ζ) ψ) := by
  let K := max h (BMS.Order.jointNorm n h κ α f).toReal
  have hK : 0 ≤ K := hh.le.trans (le_max_left ..)
  have hbound : BMS.Order.jointNorm n h κ α f ≤ ENNReal.ofReal K :=
    (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right ..))
  refine ⟨fun _ => differentiable_const _, fun _ => hmeas, K * largeReg (3*κ) ψ,
    mul_nonneg hK (Real.exp_pos _).le, fun _ _ ζ => ?_⟩
  let ξ := restrictSmooth σ hσ X ζ
  have hj := (BMS.Order.Fluct.jet_size false n h κ α f ξ ψ).trans
    (mul_le_mul_of_nonneg_right hbound zero_le)
  have hv := (BMS.Order.Line.value_le _ _ _).trans hj
  rw [← ENNReal.ofReal_mul hK] at hv
  rw [mul_assoc]
  exact ((ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hK (BMS.Order.Fluct.reg_pos ..).le)).mp hv).trans
      (mul_le_mul_of_nonneg_left (BMS.Order.Line.joint_majorant hk α ξ ψ) hK)

/-- Recover the quadratic coefficient by a centered difference and the
cubic coefficient by a third difference on the nodes `-1, 0, 1, 2`. -/
private lemma cubic_dom {r : Sm → ℝ} {f : ℂ → Sm → ℂ}
    (hn : ∀ z, Dom r (fun _ => f z))
    (hp : ∀ ζ, ∃ a b c : ℂ, ∀ z, f z ζ = z*a + z^2*b + z^3*c) : Dom r f := by
  have h₀ := hn 0
  have h₁ := hn 1
  have hm := hn (-1)
  have h₂ := hn 2
  have hq := ((h₁.add hm).times (2:ℂ)⁻¹).sub h₀
  have hc := (((h₂.sub (h₁.times 3)).add (h₀.times 3)).sub hm).times (6:ℂ)⁻¹
  have hl := ((h₁.sub h₀).sub hq).sub hc
  convert ((h₀.add (hl.power 1)).add (hq.power 2)).add (hc.power 3) using 1
  funext z ζ
  obtain ⟨a,b,c,he⟩ := hp ζ
  simp only [he]
  ring

private lemma double_node {X : Finset Blk} (hk : 0 < κ) (hh : 0 < h)
    (H : Admits n M L h κ α C b u) (ψ : BMS.Field σ hσ X) (z : ℂ) :
    Dom (regulator σ hσ κ α X)
      (fun _ ζ => doubleActivity M L C b u z X (restrictSmooth σ hσ X ζ) ψ) := by
  obtain ⟨U,V,hrep,had⟩ := H z
  rw [show doubleActivity M L C b u z X = fun ξ χ => U X ξ χ from
    funext fun ξ => (hrep.1 X ξ).symm]
  by_cases hx : IsPoly L 0 X
  · exact node_dom hk hh ψ (had.kmeas X hx ψ) (had.kfin X hx)
  · simp only [had.support X hx]
    exact Dom.zero _

private lemma double_dom {X : Finset Blk} (hk : 0 < κ) (hh : 0 < h)
    (H : Admits n M L h κ α C b u) (ψ : BMS.Field σ hσ X) :
    Dom (regulator σ hσ κ α X)
      (fun z ζ => doubleActivity M L C b u z X (restrictSmooth σ hσ X ζ) ψ) := by
  refine cubic_dom (double_node hk hh H ψ) fun ζ => ?_
  let ξ := restrictSmooth σ hσ X ζ
  let q := meshQ M L 0 u.g C u.w (ξ+ψ) * Complex.exp (-meshPotential M ∅ u.g u.m b ψ)
  exact ⟨0, q, u.activity M L 0 C X (ξ+ψ) - q, fun z => by
    rw [mul_zero, zero_add]; rfl⟩

private lemma block_dom {l : Blk} (hk : 0 < κ) (hh : 0 < h)
    (H : Admits n M L h κ α C b u) (hl : l.lev = 0) (ψ : BMS.Field σ hσ {l}) :
    Dom (regulator σ hσ κ α {l})
      (fun z ζ => Mesh.single M u.g u.m (C 0) b z (restrictSmooth σ hσ {l} ζ) ψ) := by
  refine cubic_dom (fun z => ?_) (fun ζ => ⟨_, _, _, fun z => rfl⟩)
  obtain ⟨U,V,hrep,had⟩ := H z
  rw [show Mesh.single (hσ := hσ) (x := l) M u.g u.m (C 0) b z = fun ξ χ => V l ξ χ from
    funext fun ξ => (hrep.2 l ξ).symm]
  exact node_dom hk hh ψ (had.pmeas l hl ψ) (had.pfin l hl)

theorem twins (ho : Odd L) (hk : 0 < κ) (hh : 0 < h) (hz : IsPoly L 1 Z)
    (φ : BMS.Field σ hσ Z) (H : Admits n M L h κ α C b u)
    (H₀ : Admits n M L h κ α C b u.withoutR) :
    (∀ X, Twin (regulator σ hσ κ α X) (fun z => Mesh.Step.factorK M ho d C b u φ z X)
      (fun z => Mesh.Step.factorK M ho d C b u.withoutR φ z X) (inserted ho d u φ X)) ∧
    ∀ l, Twin (regulator σ hσ κ α {l}) (fun z => Mesh.Step.factorP M ho d u.g u.m (C 0) b φ z l)
      (fun z => Mesh.Step.factorP M ho d u.g u.m (C 0) b φ z l) 0 := by
  constructor
  · intro X
    unfold Mesh.Step.factorK inserted
    by_cases hx : ∀ x ∈ X, up (L := L) x ∈ Z
    swap
    · simp only [dif_neg hx]
      exact Twin.zero _
    simp only [dif_pos hx]
    let ψ := shrinkField ho d hx φ
    have hR : Dom (regulator σ hσ κ α X)
        (fun _ ζ => u.R X (restrictSmooth σ hσ X ζ + ψ)) := by
      simpa only [double_one, Input.activity, Input.withoutR, add_zero, add_sub_cancel_left] using
        (double_node hk hh H ψ 1).sub (double_node hk hh H₀ ψ 1)
    refine ⟨double_dom hk hh H ψ, double_dom hk hh H₀ ψ, by simp [doubleActivity],
      by simp [doubleActivity], _, hR, rfl, ?_⟩
    intro z ζ
    simp only [double_eq, Input.withoutR, mul_zero, add_zero, add_sub_cancel_left, ψ]
  · intro l
    unfold Mesh.Step.factorP
    by_cases hl : up (L := L) l ∈ Z
    · simp only [dif_pos hl]
      have hlev : l.lev = 0 := Nat.succ.inj (hz.2 _ hl)
      exact Twin.same (block_dom hk hh H hlev (Mesh.Step.pull ho d φ hl)) (by simp [Mesh.single])
    · simp only [dif_neg hl]
      exact Twin.zero _

end ConformalQFT.Lattice.Mesh.Contour
