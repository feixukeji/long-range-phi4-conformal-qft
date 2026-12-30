import ConformalPhi4.WardPairNoiseCost

/-! The first and second orders in the source for a mixed corner,
with the same separation cost as the full merge. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg

namespace PairPlan
open Source FluctuationLaw
variable {U : PairPlan P} (R : U.Ready D ε) (H : A.Critical g m)
  {x : Blk} (hx : x.lev = 0) (hy : y.lev = 0)
  (hK : values K = A.bulkInput g m n)
  {j : E3 → ℝ} (hj : Ward1.BC j) {t d : ℝ} (ht : mass j ≤ t)
  (hd : d = 0 ∨ BlockGap (cover P.L {x}) (cover P.L {y}) d)
  {r : Sm → ℝ} {b : ℝ} (hr : Noise A.J.M.P r b)
variable {s q : ℂ}

def delta (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) (u : A.V x) (v : A.V y) :=
  merge A g m n j u.val v.val - merge A g m n 0 u.val v.val

include R H hx hy hK hj in
lemma Ready.factor_eq (u : A.V x) (v : A.V y) :
    merge A g m n j u.val v.val =
      response A g m n K (factor A.J.M.P (smearSource j) 1) u v := by
  have h := R.source.crossing_eq H hK (source_input hx u) (mem_singleton_self _)
    (source_input hy v) hj
  rw [show values (A.representative u) = u.val from rep_eq u,
    show values (A.representative v) = v.val from rep_eq v] at h
  exact h

include R H hx hy hK hj in
theorem Ready.delta_eq (u : A.V x) (v : A.V y) :
    delta A g m n j u v = response A g m n K (err A.J.M.P (smearSource j) 1) u v := by
  have hzero : Ward1.BC (0:E3 → ℝ) :=
    ⟨measurable_const,⟨0,fun _ => by simp⟩,⟨0,fun _ _ => rfl⟩⟩
  have he : factor A.J.M.P (smearSource 0) 1 = fun _ => 1 := by
    have h : smearSource (0:E3 → ℝ) = 0 := by funext ζ; simp [smearSource]
    funext ζ; simp [h,factor,ProbabilityTheory.variance_zero]
  rw [delta,R.factor_eq H hx hy hK hj,R.factor_eq H hx hy hK hzero,he]
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.source.orbit A
  obtain ⟨hs,hf,_⟩ := bulk_finite H R.source.small hK
  have hu := source_input hx u
  have hv := source_input hy v
  have hΔ : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  exact crossing_change (L := P.L) (e := ε) Q (by linarith [P.κp]) A.alpha_nonneg A.radius_pos
    (H.couplings R.source.small n) Q' A.S.pos hΔ hs hu.2.1.1 (rep_anchor u) hf hu.2.2.1
    hv.2.1.1 hv.2.2.1 P.odd hj

include R H hx hy hK hj in
theorem Ready.delta_even (u : A.V x) (v : A.V y)
    (hsq : (s*q)*(s*q) = 1) (hs : Parity A s u.val) (hq : Parity A q v.val) :
    part A (s*q) (delta A g m n j u v) =
      response A g m n K (evenErr A.J.M.P (smearSource j)) u v := by
  rw [R.delta_eq H hx hy hK hj]
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.source.orbit A
  obtain ⟨h₀,hf,_⟩ := bulk_finite H R.source.small hK
  have hu := source_input hx u
  have hv := source_input hy v
  have hΔ : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hsym : ∀ X φ, K X (-φ) = K X φ := by
    intro X φ
    change values K X (-φ) = values K X φ
    rw [hK]
    exact stepInputK_neg (H.adm n).support (H.adm n).symmetry _ X φ
  have hs' : ∀ X φ, A.representative u X (-φ) = s*A.representative u X φ := by
    intro X φ; rw [congrFun (rep_eq u) X,hs]
  have hq' : ∀ X φ, A.representative v X (-φ) = q*A.representative v X φ := by
    intro X φ; rw [congrFun (rep_eq v) X,hq]
  funext X φ
  exact crossing_even (L := P.L) (e := ε) Q (by linarith [P.κp]) A.alpha_nonneg A.radius_pos
    (H.couplings R.source.small n) Q' A.S.pos hΔ h₀ hu.2.1.1 (rep_anchor u) hf hu.2.2.1
    hv.2.1.1 (rep_anchor v) hv.2.2.1 hsym hs' hq' P.odd hj hsq X φ

include R H hx hy hj ht hd in
theorem Ready.delta_bounds (n : ℕ) (u : A.V x) (v : A.V y) :
    let W := delta A g m n j u v
    let b := sourcePrice N.K₁ t
    let c (x : ℝ) := ENNReal.ofReal (U.noisePrice * x * (2:ℝ)^(-d/2) *
      Anchored.size u * Anchored.size v)
    large A 1 0 P.κ W ≤ c (Real.sqrt b * mass j) ∧
    ∀ s q : ℂ, (s*q)*(s*q) = 1 → Parity A s u.val → Parity A q v.val →
      large A 1 0 P.κ (part A (s*q) W) ≤ c (b * mass j^2) := by
  intro W b c
  obtain ⟨K,hK⟩ := H.represents n
  have he : values (A := A) K = A.bulkInput g m n := hK
  obtain ⟨h₁,h₂⟩ := source_noise A.J.M hj ht
  unfold W
  constructor
  · rw [R.delta_eq H hx hy he hj]; exact R.noise_bound H hx hy he hd h₁ u v
  intro s q hsq hs hq
  rw [R.delta_even H hx hy he hj u v hsq hs hq]
  exact R.noise_bound H hx hy he hd h₂ u v

end PairPlan
end
end ConformalPhi4.Volume
