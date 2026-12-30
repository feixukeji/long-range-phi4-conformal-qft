import ConformalQFT.TwistedVacuumCost

/-! The marked extraction on the actual orbit. The estimate compares
with the single integrated polymer before scalar division. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Adj At Supported Pol Activities Slice small diskRate jpCost atCost rep upper)
open Cluster Polymer Extraction Reblock Ins ActBound
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance meshPotential meshExtract Volume.fibreLoss Dg
local instance (priority := high) extractEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {h κ δ ρ r R : ℝ} {w : Pol a ℝ} {X : Finset (Volume.Site a)}

def totalCost (w : Pol a ℝ) (r : ℝ) (X : Finset (Volume.Site a)) :=
  Volume.exCost r w X + 2 * (2^X.card * w X)

lemma cost_nonneg (hw : ∀ X, 0 ≤ w X) (hr : 0 ≤ r) (X : Finset (Volume.Site a)) :
    0 ≤ totalCost w r X :=
  add_nonneg (mul_nonneg (by positivity) (nact_nonneg (object_nonneg hw hr) X))
    (mul_nonneg zero_le_two (mul_nonneg (by positivity) (hw _)))

lemma adjust {T U D : Sm → ℂ} {z : ℂ} (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hw : ∀ X, 0 ≤ w X)
    (hz : ‖z‖ ≤ 2^X.card ∧ ‖z-1‖ ≤ δ*2^X.card)
    (ht : JetBd h κ X (fun φ => T φ - U φ) (δ*ρ * rawCost w r X))
    (hu : JetBd h κ X U (ρ*w X))
    (hd : JetBd h κ X (U-D) (δ*ρ*w X)) :
    JetBd h κ X (fun φ => z*T φ-D φ) (δ*ρ*totalCost w r X) ∧
      JetBd h κ X D (2*ρ*totalCost w r X) := by
  have hδp := hδ.1.le
  have hs := hw X
  have hc : 0 ≤ rawCost w r X := nact_nonneg (object_nonneg hw hr) X
  have hx : totalCost w r X = 2^X.card * rawCost w r X + 2*(2^X.card * w X) := rfl
  have hpow := one_le_pow₀ (n := X.card) (one_le_two (α := ℝ))
  constructor
  · have ht' := plus (plus (ht.smul z) (hu.smul (z-1))) hd
    have he : (fun φ => z*T φ-D φ) =
        (fun φ => z*(T φ-U φ)) + (fun φ => (z-1)*U φ) + (U-D) := by
      funext φ; simp only [Pi.add_apply,Pi.sub_apply]; ring
    rw [he]
    refine mono ht' ?_
    rw [hx]
    have h₁ := mul_le_mul_of_nonneg_right hz.1 (by positivity : 0 ≤ δ*ρ*rawCost w r X)
    have h₂ := mul_le_mul_of_nonneg_right hz.2 (by positivity : 0 ≤ ρ*w X)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ δ*ρ*w X)]
  have he : D = U - (U-D) := (sub_sub_cancel _ _).symm
  refine ((hu.sub hd).mono (r := 2*ρ*totalCost w r X) ?_).congr ?_
  · rw [hx]
    have h₁ := mul_le_mul_of_nonneg_right hδ.2 (by positivity : 0 ≤ ρ*w X)
    have h₂ := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ ρ*w X)
    linarith only [h₁,h₂,show 0 ≤ 2^X.card * ρ * rawCost w r X by positivity,
      show 0 ≤ ρ*w X by positivity]
  intro φ _
  exact (congrFun he φ).symm

variable {S : System} [NeZero S.L] {g m : ℝ} {K : 𝓢(ℝ,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)

theorem extract_linear (k : ℕ) (ha : Odd a) (hb : 29 ≤ a)
    (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (Volume.offset z)) (S.P k) (S.P k))
    (htune : S.Tuned g m) (hh : 0 < h) (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hρ : 0 ≤ ρ)
    (hR : 1 < R) (hr : 0 ≤ r) (hv : diskRate R ≤ δ*r)
    (hst : Counterterm.Stable (hσ := (by decide : 2 ≤ 6))
      10 (depth S k*S.L) S.L false h κ R (coupling S g m k) (scaledMass S g m k)
      (C S (k+1) 0) (counter S g m k))
    (hz : ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm S.L l, localZero S g m k W l‖ ≤ δ/2)
    {W : Activities (a*S.L)} {i : Volume.Site (a*S.L)} (hi : At i W)
    (j : Sm → ℂ) (hw : ∀ X, 0 ≤ w X)
    (hj : ∀ X, JetBd h κ X (ordinary hs S g m k ha X) (δ*w X) ∧
      JetBd h κ X (response hs S g m k ha j W X) (ρ*w X) ∧
      JetBd h κ X (response hs S g m k ha j W X - direct hs S g m k ha j W X) (δ*ρ*w X))
    (X : Finset (Volume.Site a)) :
    JetBd h κ X (forward hs S g m k ha j W X - direct hs S g m k ha j W X)
      (δ*ρ*totalCost w r X) ∧
    JetBd h κ X (direct hs S g m k ha j W X) (2*ρ*totalCost w r X) := by
  have hd := disk k hb ht htune hh hst
  have he := extraction_tail (H := plain (S := S) hs k ha g m)
    (J := perturbed hs k ha g m j W) hd hR hr hδ hρ hv hw
    (fun Y => (hj Y).1) (fun Y => (hj Y).2.1) (response_off hs k ha g m hi j) X
  have hcost := vacuum_cost k hb ht htune hδ hz X
  have herr := adjust (T := differenceAt hs k ha g m j W X) hδ hρ hr hw
    hcost he (hj X).2.1 (hj X).2.2
  refine ⟨herr.1.congr ?_,herr.2⟩
  intro φ hp
  rw [Pi.sub_apply,forward_eq hs k ha g m j W X hp]

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
