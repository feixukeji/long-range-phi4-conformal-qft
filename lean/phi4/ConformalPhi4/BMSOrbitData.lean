import ConformalPhi4.BMSCriticalFamily
import ConformalPhi4.BMSLayerStep
import ConformalPhi4.BMSRealStep
import ConformalPhi4.BMSFieldMeasurable

/-! 临界轨道的耦合、Wick 方差和全层活动度。 -/
open MeasureTheory Finset
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Layers Classical
noncomputable section

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

structure Orbit (P : Plan N) (e : ℝ) where
  S : Stage P e
  J : ℕ → S.rg.Shell
  norm : RG.Normalized J S.D
  g : ℝ
  m : ℝ
  crit : S.Critical J g m

namespace Orbit

variable (O : Orbit P e)
abbrev u := O.S.path O.J O.g O.m
abbrev x (i : ℕ) := O.S.rg.input (O.u i)
abbrev D (i : ℕ) := (O.J i).D.cov
abbrev gk (i : ℕ) := O.S.gbar + (O.u i).1
abbrev μk (i : ℕ) := (O.u i).2.1
abbrev ck (i : ℕ) := (O.D i).C 0
abbrev ct (i : ℕ) := (P.L:ℝ) ^ (-(2 * scalingDimension e)) * (O.D i).Cp 0

theorem cp (i : ℕ) : (O.D i).Cp = (O.D (i+1)).C := (O.norm.next i).trans (O.norm.wick _).symm

theorem adm (i : ℕ) : O.S.rg.Adm (O.x i) :=
  O.S.rg.input_adm O.S.scales.box ((O.crit.box i).trans (by norm_num))

theorem step (i : ℕ) : O.x (i+1) =
    { (O.J i).out (O.u i) with R := relabelRemainder P.L 0 1 ((O.J i).out (O.u i)).R } :=
  (O.J i).flow_eq (O.adm i)

theorem xg (i : ℕ) : (O.x i).g = (O.gk i : ℂ) := (Complex.ofReal_add ..).symm
theorem xm (i : ℕ) : (O.x i).m = (O.μk i : ℂ) := rfl

theorem ck_bound (i : ℕ) : |O.ck i| ≤ N.K₁ := by
  have h := ((O.J i).D.shortDistance 0 (zeroIndex 2).property 0 (by simp [euclideanLength])).1
  rw [pa_zero] at h
  exact h

theorem ct_bound (i : ℕ) : |O.ct i| ≤ N.K₁ := by
  have h : 0 ≤ scalingDimension e := O.S.par.d0
  unfold ct
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos P.L1.le (by linarith))).trans (O.J i).cp_bound

theorem g_bound (i : ℕ) : |O.gk i - O.S.gbar| ≤ O.S.gbar / 2 := by
  have h : 2 * O.S.rg.a ≤ O.S.gbar / 2 := O.S.scales.box.quartic
  rw [gk, add_sub_cancel_left]
  exact (O.crit.quartic i).trans (by linarith [O.S.rg.ap])

theorem m_bound (i : ℕ) : |O.μk i| ≤ e := by
  refine (O.crit.mass i).trans ?_
  rw [Real.rpow_two, sq, ← mul_assoc]
  exact mul_le_of_le_one_left O.S.sm.range.1.le O.S.sm.m

theorem good_at (i : ℕ) {c : ℝ} (hc : |c| ≤ N.K₁) :
    Good (O.S.gbar/2) (P.coeff*e) (O.gk i) (O.μk i) c := by
  obtain ⟨_, hlo, hhi, h₂, h₀, _⟩ := wick_coefficient_bounds O.S.sm.range.1 N.lo_pos
    O.S.lower O.S.upper (O.g_bound i) (O.m_bound i) hc
  exact ⟨hlo,hhi,h₂,h₀⟩

theorem good (i : ℕ) : Good (O.S.gbar/2) (P.coeff*e) (O.gk i) (O.μk i) (O.ck i) :=
  O.good_at i (O.ck_bound i)

theorem goodt (i : ℕ) : Good (O.S.gbar/2) (P.coeff*e) (O.gk i) (O.μk i) (O.ct i) :=
  O.good_at i (O.ct_bound i)

theorem init_g : O.gk 0 = N.ℓ ^ e * O.g := by
  change O.S.gbar + (N.ℓ ^ e * O.g - O.S.gbar) = _
  ring

theorem init_m : O.μk 0 = N.ℓ ^ ((3+e)/2) * O.m := rfl

theorem init_w : (O.x 0).w = 0 := by
  apply weighted_ext
  change (toWeighted (O.u 0).2.2.2.val).data = _
  rw [toWeighted_data]
  rfl

theorem init_r : (O.x 0).R = fun _ _ => 0 := rfl

/-- 规范场上的第 i 层活动度。 -/
def kNorm (i : ℕ) (X : Finset Blk) (φ : Sm) : ℂ :=
  stepInputK P.L 0 (O.D i).C (O.x i) X (restrictSmooth O.S.rg.σ O.S.rg.hσ X φ)

def kReal (i : ℕ) (X : Finset Blk) (φ : Sm) : ℝ := (O.kNorm i X φ).re

/-- 在物理场上求值，非法聚合物补零。 -/
def K (X : Finset Blk) (φ : Sm) : ℝ :=
  if h : ∃ i, IsPoly P.L i X then
    O.kReal h.choose (X.image (blockAtLayer 0)) (lv O.S.par P.L h.choose φ)
  else 0

theorem K_poly {i : ℕ} {X : Finset Blk} (h : IsPoly P.L i X) (φ : Sm) :
    O.K X φ = O.kReal i (X.image (blockAtLayer 0)) (lv O.S.par P.L i φ) := by
  have he : ∃ j, IsPoly P.L j X := ⟨i,h⟩
  obtain ⟨x,hx⟩ := h.1.1
  have hq := (he.choose_spec.2 x hx).symm.trans (h.2 x hx)
  rw [K, dif_pos he, hq]

theorem K_zero (X : Finset Blk) (h : ¬ (∃ i, 1 ≤ i ∧ IsPoly P.L i X)) : O.K X = 0 := by
  funext φ
  by_cases he : ∃ i, IsPoly P.L i X
  · obtain ⟨i,hi⟩ := he
    have : i = 0 := by by_contra hn; exact h ⟨i, Nat.one_le_iff_ne_zero.mpr hn, hi⟩
    subst i
    rw [O.K_poly hi]
    simp only [kReal, kNorm, stepInputK, O.init_w, localQ_zero_kernel, O.init_r,
      zero_mul, add_zero, Complex.zero_re, Pi.zero_apply]
  · exact dif_neg he

theorem K_lift (i : ℕ) {X : Finset Blk} (h : ∀ x ∈ X, x.lev = 0) (φ : Sm) :
    O.K (liftX i X) φ = O.kReal i X (lv O.S.par P.L i φ) := by
  have he : (liftX i X).image (blockAtLayer 0) = X := by
    unfold liftX
    rw [image_image]
    have heq : X.image (blockAtLayer 0 ∘ liftB i) = X.image id :=
      image_congr fun x hx => Blk.ext (h x hx).symm rfl
    rw [heq, image_id]
  have hl (x : Blk) (hx : x ∈ liftX i X) : x.lev = i := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simp [liftB,h y hy]
  by_cases hX : IsPoly P.L i (liftX i X)
  · rw [O.K_poly hX, he]
  · have hn : ¬ IsPoly P.L 0 X := fun hh => hX
      ⟨(conn_map (inj i) (touch P.odd.pos i) _).mpr hh.1,hl⟩
    have hz : ¬ (∃ j, 1 ≤ j ∧ IsPoly P.L j (liftX i X)) :=
      fun ⟨_,_,hj⟩ => hX ⟨hj.1,hl⟩
    have hr : SupportedOnPolymers P.L 0 (O.x i).R := (O.adm i).support
    rw [O.K_zero _ hz, kReal, kNorm, stepInputK_supported _ hr X hn]
    rfl

end Orbit
end
end ConformalPhi4.BMS
