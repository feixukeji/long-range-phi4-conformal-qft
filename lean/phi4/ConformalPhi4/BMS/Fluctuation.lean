import ConformalPhi4.BMS.FluctuationTerm

/-! 附录 A，B9。一般双场活动度的涨落积分。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
attribute [local irreducible] Dg

namespace Fluct
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {p K₁ K₀ Kᵥ Cₗ A κ κ' c γK ε gbar cₗ h r α : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {g m : ℂ}
  {K : ∀ X, DoubleActivity n σ hσ X} {P : ∀ l : Blk, DoubleActivity n σ hσ {l}}

private lemma estimates (ho : Odd L) (hl : 180 ≤ L) (hs : 4 ≤ σ) (hK : 0 < K₁)
    (hk : 0 < κ) (hbudget : 10*κ ≤ GaussianSquare.budget K₁ σ)
    (hk' : κ' ∈ Set.Ioc 0 κ) (hc : 0 < c) (hg : 0 < gbar) (he : ε ∈ Set.Ioc (0:ℝ) (1/5))
    (H : LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε gbar p D M)
    (hgm : InCouplingRange A gbar (1/6) g m) (star : Bool) :
    Bounds star n σ L hσ ε (activityRadius c gbar)
      (if star then referenceRadius L ε else activityRadius c gbar)
      κ (fluctuationStrength L ε κ') D.cov M.P g m := by
  have hh : 0 < activityRadius c gbar := by unfold activityRadius; positivity
  have ht : 0 < referenceRadius L ε := by have := ho.pos; unfold referenceRadius; positivity
  refine ⟨hs,hl,he.2,hh,by split <;> assumption,hk,?_,?_,?_⟩
  · intro X hx
    exact (regulator_bound hK (by positivity : 0 < 3*κ) (by linarith)
      (show κ' ∈ Set.Ioc 0 (3*κ) from ⟨hk'.1,by linarith [hk'.2]⟩)
      ho.pos he.1 M hx (0 : Field σ hσ X)).2.1
  · intro X hx φ
    have hj := H.regulator X 0 hx φ
    cases star
    · exact ⟨hj.2.2.1,hj.2.2.2.2.2⟩
    · exact ⟨hj.2.1,hj.2.2.2.2.1.trans_eq (mul_one _).symm⟩
  · intro Z hz X φ
    let Y := blockRegion Z \ scaledRegion L X
    have hy : MeasurableSet Y := (region_meas _).diff (scaled_meas ho.pos X)
    have hv := (H.stability Z 1 hz.2 Y hy Set.sdiff_subset g m hgm).2.2 φ
    have hn : positiveBlocks Z Y ≤ Z.card := card_filter_le _ _
    have hn' : (2:ℝ≥0∞) ^ positiveBlocks Z Y ≤ 2 ^ Z.card :=
      pow_le_pow_right₀ (by norm_num) hn
    cases star
    · refine hv.1.trans (le_trans ?_ hn')
      have hq : 0 ≤ quarticOn Y φ := sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
      have hu : Real.exp (-(gbar/4) * quarticOn Y φ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq)
      refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hu)).trans_eq ?_
      rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
    · exact hv.2.trans hn'

def total (star : Bool) (L : ℕ) (r κ α : ℝ) (K : ∀ X, DoubleActivity n σ hσ X)
    (P : ∀ l : Blk, DoubleActivity n σ hσ {l}) :=
  polymerNorm L 0 0 (kSize star r κ α K) + pSize star r κ α P

private lemma finite_parts {star : Bool} (ho : Odd L)
    (hf : total star L r κ α K P ≠ ⊤) :
    (∀ X, IsPoly L 0 X → kSize star r κ α K X ≠ ⊤) ∧
    (∀ l : Blk, l.lev = 0 → size star n r κ α (fun ζ φ => P l ζ φ) ≠ ⊤) := by
  obtain ⟨hn,hp⟩ := ENNReal.add_ne_top.mp hf
  exact ⟨fun X hx => ne_top_of_le_ne_top hn (le_polymerNorm ho.pos le_rfl hx _),
    fun l hl => ne_top_of_le_ne_top hp (le_iSup (fun x : {x : Blk // x.lev = 0} =>
      size star n r κ α (fun ζ φ => P x.val ζ φ)) ⟨l,hl⟩)⟩

private lemma global {star : Bool} (ho : Odd L) (hp : buffer p ^ 9 ≤ (L:ℝ))
    (B : Bounds star n σ L hσ ε h r κ α D.cov M.P g m)
    (H : Admissible L h κ α K P)
    (hC : ((n:ℝ)+1) * fee L p ≤ Cₗ)
    (hc : cₗ ≤ ((Dg L:ℝ) * fee L p)⁻¹)
    (hs : total star L r κ α K P ≤ ENNReal.ofReal cₗ) :
    polymerNorm L 1 p (fun Z => output star n r κ
      (fluctuationFor n L ho ε D.cov M.P g m K P Z)) ≤
      ENNReal.ofReal Cₗ * total star L r κ α K P := by
  let N := kSize star r κ α K
  let β := (polymerNorm L 0 0 N).toReal
  let d := (pSize star r κ α P).toReal
  have hβ : 0 ≤ β := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  obtain ⟨hk,hp'⟩ := ENNReal.add_ne_top.mp hfin
  have hn : polymerNorm L 0 0 N = ENNReal.ofReal β := (ENNReal.ofReal_toReal hk).symm
  have he : total star L r κ α K P = ENNReal.ofReal (β+d) := by
    rw [total,ENNReal.ofReal_add hβ hd,← hn,show ENNReal.ofReal d = _ from ENNReal.ofReal_toReal hp']
  have hD := zero_lt_one.trans_le (one_le_Dg (L := L))
  have hfee := fee_pos ho p
  have hsmall : Dg L * (fee L p * (β+d)) ≤ 1 := by
    have hu := (he.symm.le.trans hs).trans (ENNReal.ofReal_le_ofReal hc)
    have hv := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ((Dg L:ℝ) * fee L p)⁻¹)).mp hu
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  have hk' (X) : N X ≠ ⊤ := by
    by_cases hx : IsPoly L 0 X
    · exact (finite_parts ho hfin).1 X hx
    · exact (H.zero star r X hx).trans_ne ENNReal.zero_ne_top
  refine (Fluct.global_sum ho B.hl hp hd hβ (H.zero star r) hn.le hsmall
    (local_bound ho B H hk' hp')).trans ?_
  rw [he,ENNReal.ofReal_mul hfee.le,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (ENNReal.ofReal_le_ofReal hC)) zero_le
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one]

end Fluct

open Fluct

/-- 一般双场涨落积分步，联合范数及零场范数。 -/
theorem fluctuation_uniform (n : ℕ) (p : ℝ) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) (hL : Odd L), L₀ ≤ L →
    ∃ C : ℝ, 0 < C ∧ ∃ b : ℝ, 0 < b ∧
    ∀ {K₁ K₀ Kᵥ Cₗ A κ κ' c γK ε gbar cₗ : ℝ} {σ : ℕ} (hσ : 2 ≤ σ),
    4 ≤ σ → 0 < K₁ → 0 < κ → 10*κ ≤ GaussianSquare.budget K₁ σ →
    κ' ∈ Set.Ioc 0 κ → 0 < c → 0 < gbar → ε ∈ Set.Ioc (0:ℝ) (1/5) →
    C ≤ Cₗ → 0 < cₗ → cₗ ≤ b →
    ∀ (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D),
    LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) γK σ L hσ ε gbar p D M →
    ∀ g m, InCouplingRange A gbar (1 / 6) g m →
    ∀ (K : ∀ X, DoubleActivity n σ hσ X) (P : ∀ l : Blk, DoubleActivity n σ hσ {l}),
    (∀ X, ¬ IsPoly L 0 X → ∀ ζ φ, K X ζ φ = 0) →
    (∀ X, IsPoly L 0 X → ∀ φ : Field σ hσ X,
      Measurable (fun ζ : Sm => K X (restrictSmooth σ hσ X ζ) φ)) →
    (∀ l : Blk, l.lev = 0 → ∀ φ : Field σ hσ {l},
      Measurable (fun ζ : Sm => P l (restrictSmooth σ hσ {l} ζ) φ)) →
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let α := fluctuationStrength L ε κ'
    let s := polymerNorm L 0 0 (fun X => jointNorm n h κ α fun ζ φ => K X ζ φ) +
      ⨆ l : {l : Blk // l.lev = 0}, jointNorm n h κ α fun ζ φ => P l.val ζ φ
    let sstar := polymerNorm L 0 0 (fun X => fluctNorm n hstar κ α fun ζ φ => K X ζ φ) +
      ⨆ l : {l : Blk // l.lev = 0}, fluctNorm n hstar κ α fun ζ φ => P l.val ζ φ
    let S := fluctuationFor n L hL ε D.cov M.P g m K P
    (s ≤ ENNReal.ofReal cₗ →
      globalFieldNorm n L 1 p h κ S ≤ ENNReal.ofReal Cₗ * s) ∧
    ((∀ X, IsPoly L 0 X → jointNorm n h κ α (fun ζ φ => K X ζ φ) ≠ ⊤) →
      (∀ l : Blk, l.lev = 0 → jointNorm n h κ α (fun ζ φ => P l ζ φ) ≠ ⊤) →
      sstar ≤ ENNReal.ofReal cₗ →
      globalZeroNorm n L 1 p hstar S ≤ ENNReal.ofReal Cₗ * sstar) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (buffer p ^ 9)
  refine ⟨max 180 N,by omega,?_⟩
  intro L hL hlarge
  have hl : 180 ≤ L := by omega
  have hp : buffer p ^ 9 ≤ (L:ℝ) := hN.trans (by exact_mod_cast (show N ≤ L by omega))
  have hD := zero_lt_one.trans_le (one_le_Dg (L := L))
  have hf := fee_pos hL p
  refine ⟨((n:ℝ)+1) * fee L p,by positivity,((Dg L:ℝ)*fee L p)⁻¹,by positivity,?_⟩
  intro K₁ K₀ Kᵥ Cₗ A κ κ' c γK ε gbar cₗ σ hσ hs hK hk hb hk' hc hg he hC _ hsmall
    D M H g m hgm K P hsup hm hm' h hstar α s sstar S
  have B := estimates hL hl hs hK hk hb hk' hc hg he H hgm
  constructor
  · intro hu
    have hfin : total false L h κ α K P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
    obtain ⟨hkf,hpf⟩ := finite_parts hL hfin
    exact Fluct.global hL hp (B false)
      (show Admissible L h κ α K P from ⟨hsup,hm,hm',hkf,hpf⟩) hC hsmall hu
  · intro hkf hpf hu
    exact Fluct.global hL hp (B true)
      (show Admissible L h κ α K P from ⟨hsup,hm,hm',hkf,hpf⟩) hC hsmall hu

end
end ConformalPhi4.BMS.Order
