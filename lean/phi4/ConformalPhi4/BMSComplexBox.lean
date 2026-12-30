import ConformalPhi4.BMSConcreteFlow

/-! 真实盒的复直线邻域与 B12 的两个输入范数。 -/

open scoped ENNReal
open Finset
namespace ConformalPhi4.BMS
open Tiling Classical
noncomputable section

private theorem on_polymer_sum {σ L i : ℕ} {hσ : 2 ≤ σ}
    (N : ∀ X : Finset Blk, (Field σ hσ X → ℂ) → ℝ≥0∞)
    (z : ℂ) (R S : RemainderData σ hσ)
    (ht : ∀ X, IsPoly L i X → N X (fun φ => R X φ + z * S X φ) ≤
        N X (R X) + ENNReal.ofReal ‖z‖ * N X (S X)) :
    polymerNorm L i 0 (fun X => N X (fun φ => R X φ + z * S X φ)) ≤
      polymerNorm L i 0 (fun X => N X (R X)) +
      ENNReal.ofReal ‖z‖ * polymerNorm L i 0 (fun X => N X (S X)) := by
  rw [← polymerNorm_mul]
  exact (polymerNorm_mono_poly ht).trans (polymerNorm_add_le L i 0 _ _)

namespace RG
variable (s : RG)

def direction (w : s.Point) : s.Input :=
  ⟨(w.1 : ℂ), (w.2.1 : ℂ), toWeighted w.2.2.2.val, w.2.2.1.val⟩

abbrev line (u w : s.Point) (z : ℂ) := affineInput (s.input u) (s.direction w) z

theorem line_zero (u w : s.Point) : s.line u w 0 = s.input u := by
  have hk : (s.line u w 0).w = (s.input u).w := by
    apply weighted_ext
    change (s.input u).w.data + (0:ℂ) • (s.direction w).w.data = _
    rw [zero_smul, add_zero]
  change StepInput.mk _ _ (s.line u w 0).w _ = _
  rw [hk]
  simp [direction, input]

theorem line_one (u v : s.Point) : s.line u (v - u) 1 = s.input v := by
  have hk : (s.line u (v - u) 1).w = (s.input v).w := by
    apply weighted_ext
    change (toWeighted u.2.2.2.val).data + (1:ℂ) • (toWeighted (v - u).2.2.2.val).data =
      (toWeighted v.2.2.2.val).data
    rw [one_smul, toWeighted_data, toWeighted_data, toWeighted_data]
    change u.2.2.2.val.val + (v.2.2.2.val.val - u.2.2.2.val.val) = _
    abel
  change StepInput.mk _ _ (s.line u (v - u) 1).w _ = _
  rw [hk]
  simp [direction, input, add_assoc]

theorem ap : 0 < s.a := Real.rpow_pos_of_pos s.pos _
theorem bp : 0 < s.b := Real.rpow_pos_of_pos s.pos _
theorem rp : 0 < s.r := Real.rpow_pos_of_pos s.pos _
theorem size_nn (u : s.Point) : 0 ≤ s.size u := (abs_nonneg _).trans (le_max_left _ _)

theorem coord (u : s.Point) :
    |u.1| ≤ s.size u * s.a ∧ |u.2.1| ≤ s.size u * s.b ∧
    ‖u.2.2.1‖ ≤ s.size u * s.r ∧ ‖u.2.2.2‖ ≤ s.size u * s.cw := by
  have h : s.size u ≤ s.size u := le_rfl
  change max |u.2.1 / s.b| (max |u.1 / s.a| (max (‖u.2.2.1‖ / s.r) (‖u.2.2.2‖ / s.cw))) ≤ s.size u at h
  simp only [max_le_iff, abs_div, abs_of_pos s.ap, abs_of_pos s.bp] at h
  exact ⟨(div_le_iff₀ s.ap).1 h.2.1, (div_le_iff₀ s.bp).1 h.1,
    (div_le_iff₀ s.rp).1 h.2.2.1, (div_le_iff₀ s.wp).1 h.2.2.2⟩

theorem size_sub {u v : s.Point} (hu : s.size u ≤ 1/4) (hv : s.size v ≤ 1/4) :
    s.size (v-u) ≤ 1/2 := by
  obtain ⟨g,m,r,w⟩ := s.coord u
  obtain ⟨g',m',r',w'⟩ := s.coord v
  have aux (p : ℝ) (hp : 0 < p) : s.size v * p + s.size u * p ≤ (1/2)*p := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  simp only [size, boxNorm, nrm, max_le_iff, abs_div, abs_of_pos s.ap, abs_of_pos s.bp,
    div_le_iff₀ s.ap, div_le_iff₀ s.bp, div_le_iff₀ s.rp, div_le_iff₀ s.wp, Prod.fst_sub, Prod.snd_sub]
  exact ⟨(abs_sub _ _).trans ((add_le_add m' m).trans (aux _ s.bp)),
    (abs_sub _ _).trans ((add_le_add g' g).trans (aux _ s.ap)),
    (norm_sub_le _ _).trans ((add_le_add r' r).trans (aux _ s.rp)),
    (norm_sub_le v.2.2.2 u.2.2.2).trans ((add_le_add w' w).trans (aux _ s.wp))⟩

theorem size_eq_zero {w : s.Point} (he : s.size w = 0) : w = 0 := by
  have h := s.coord w
  simp only [he, zero_mul, abs_nonpos_iff, norm_le_zero_iff] at h
  have hk : w.2.2.2 = 0 := by
    have hz := le_antisymm h.2.2.2 (norm_nonneg w.2.2.2)
    exact (@norm_eq_zero (↥realKernelSpace) _ w.2.2.2).mp hz
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 hk))

abbrev F (R : RemainderData s.σ s.hσ) := globalFieldNorm s.L 0 0 s.h s.κ R
abbrev Z (R : RemainderData s.σ s.hσ) := globalZeroNorm s.L 0 0 s.t R
abbrev E := ENNReal.ofReal (s.ε ^ 2)

set_option maxHeartbeats 1200000 in
theorem line_norm (u w : s.Point) (z : ℂ) :
    s.E * s.F (s.line u w z).R ≤ ENNReal.ofReal (‖u.2.2.1‖ + ‖z‖ * ‖w.2.2.1‖) ∧
    s.Z (s.line u w z).R ≤ ENNReal.ofReal (‖u.2.2.1‖ + ‖z‖ * ‖w.2.2.1‖) := by
  let R := u.2.2.1.val
  let S := w.2.2.1.val
  have hR := s.rem_class u.2.2.1
  have hS := s.rem_class w.2.2.1
  rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
    s.norm_rem, s.norm_rem]
  have hF : s.F (s.line u w z).R ≤ s.F R + ENNReal.ofReal ‖z‖ * s.F S := by
    refine on_polymer_sum (fun _ => fieldNorm s.h s.κ) z R S ?_
    intro X hX
    obtain ⟨A,hA⟩ := hR.regular X hX
    obtain ⟨B,hB⟩ := hS.regular X hX
    dsimp only [R,S]
    rw [← hA, ← hB]
    exact (fieldNorm_add_le s.h s.κ A (B.smul z)).trans
      (add_le_add le_rfl (fieldNorm_smul_le s.h s.κ z B))
  have hZ : s.Z (s.line u w z).R ≤ s.Z R + ENNReal.ofReal ‖z‖ * s.Z S := by
    refine on_polymer_sum (fun _ => zeroFieldNorm s.t) z R S ?_
    intro X hX
    obtain ⟨A,hA⟩ := hR.regular X hX
    obtain ⟨B,hB⟩ := hS.regular X hX
    dsimp only [R,S]
    rw [← hA, ← hB]
    exact (fieldJet_add_le A (B.smul z) s.t 0).trans
      (add_le_add le_rfl (fieldJet_smul_le z B s.t 0))
  constructor
  · refine (mul_le_mul_of_nonneg_left hF (show 0 ≤ s.E from zero_le)).trans ?_
    rw [mul_add, mul_left_comm s.E (ENNReal.ofReal ‖z‖)]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
  · exact hZ.trans (add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le))


structure Box : Prop where
  quartic : 2 * s.a ≤ s.gbar / 2
  mass : 2 * s.b ≤ s.A * s.gbar ^ (2 - 1/64 : ℝ)
  kernel : 2 * s.cw ≤ s.A
  field : 2 * s.r ≤ s.ε ^ 2 * (s.A * s.gbar ^ (3/4 - 1/64 : ℝ))
  zero : 2 * s.r ≤ s.A * s.gbar ^ (11/4 - 1/64 : ℝ)

theorem line_bound (u w : s.Point) (z : ℂ) (hz : s.size u + ‖z‖ * s.size w ≤ 2) :
    s.E * s.F (s.line u w z).R ≤ ENNReal.ofReal (2 * s.r) ∧
    s.Z (s.line u w z).R ≤ ENNReal.ofReal (2 * s.r) := by
  have hn := (add_le_add (s.coord u).2.2.1
    (mul_le_mul_of_nonneg_left (s.coord w).2.2.1 (norm_nonneg z)))
  rw [← mul_assoc, ← add_mul] at hn
  have ht := ENNReal.ofReal_le_ofReal (hn.trans (mul_le_mul_of_nonneg_right hz s.rp.le))
  exact ⟨(s.line_norm u w z).1.trans ht, (s.line_norm u w z).2.trans ht⟩

set_option maxHeartbeats 1200000 in
theorem line_adm (B : s.Box) (u w : s.Point) (z : ℂ) (hz : s.size u + ‖z‖ * s.size w ≤ 2) :
    s.Adm (s.line u w z) := by
  have bound {x y p : ℝ} (hp : 0 < p) (hx : x ≤ s.size u * p) (hy : y ≤ s.size w * p) :
      x + ‖z‖ * y ≤ 2 * p := by
    have ht := add_le_add hx (mul_le_mul_of_nonneg_left hy (norm_nonneg z))
    rw [← mul_assoc, ← add_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hz hp.le)
  have hR := s.rem_class u.2.2.1
  have hS := s.rem_class w.2.2.1
  have hh := s.line_bound u w z hz
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hh.2.trans (ENNReal.ofReal_le_ofReal B.zero)⟩
  · change ‖(s.gbar : ℂ) + u.1 + z * w.1 - s.gbar‖ ≤ _
    rw [add_assoc, add_sub_cancel_left]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (bound s.ap (s.coord u).1 (s.coord w).1).trans B.quartic
  · change ‖(u.2.1 : ℂ) + z * w.2.1‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (bound s.bp (s.coord u).2.1 (s.coord w).2.1).trans B.mass
  · rw [← norm_ofWeighted]
    change ‖(toWeighted u.2.2.2.val).data + z • (toWeighted w.2.2.2.val).data‖ ≤ _
    rw [toWeighted_data, toWeighted_data]
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    exact (bound s.wp (s.coord u).2.2.2 (s.coord w).2.2.2).trans B.kernel
  · intro X hX φ
    simp only [line, affineInput, direction, input, hR.symmetry.even X hX, hS.symmetry.even X hX]
  · intro X hX a φ ψ hr
    simp only [line, affineInput, direction, input, hR.symmetry.translation X hX a φ ψ hr,
      hS.symmetry.translation X hX a φ ψ hr]
  · intro X hX a φ ψ hr
    simp only [line, affineInput, direction, input, hR.symmetry.reflection X hX a φ ψ hr,
      hS.symmetry.reflection X hX a φ ψ hr]
  · intro X hX φ
    simp only [line, affineInput, direction, input, hR.support X hX, hS.support X hX, mul_zero, add_zero]
  · intro X hX
    obtain ⟨A,hA⟩ := hR.regular X hX
    obtain ⟨D,hD⟩ := hS.regular X hX
    refine ⟨A.add (D.smul z), ?_⟩
    simp only [line, affineInput, direction, input, Activity.add, Activity.smul, hA, hD, smul_eq_mul]
  · have h := hh.1.trans (ENNReal.ofReal_le_ofReal B.field)
    rw [ENNReal.ofReal_mul (sq_nonneg _)] at h
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos s.pos 2)).ne'
      ENNReal.ofReal_ne_top).mp h

theorem input_adm (B : s.Box) {u : s.Point} (hu : s.size u ≤ 1) : s.Adm (s.input u) := by
  rw [← s.line_zero u u]
  exact s.line_adm B _ _ _ (by rw [norm_zero, zero_mul, add_zero]; linarith)

end RG
end
end ConformalPhi4.BMS
