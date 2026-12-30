import ConformalQFT.MovingBox
import ConformalQFT.MeshLineNorm

/-! The complex line disk stays inside the moving box. The two endpoints
have the same kernel, and the four variable coordinates share one bound. -/

namespace ConformalQFT.Lattice.Moving.Stage
open Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal

theorem line_ball {s : Stage} {u v : State} {p : ℝ} (hh : 0 < s.h) (ht : 0 < s.t)
    (he : 0 < s.e) (hu : s.Ball (1/4) u) (hv : s.Regular v) (hp : 0 < p)
    (hne : s.Near p u v) (hm : ‖v.m-u.m‖ ≤ p*s.m) (z : ℂ) (hz : z ∈ lineDisk p) :
    s.Ball 2 (u.line (v.diff u) z) := by
  have hd : 1/4 + ‖z‖ * p ≤ 2 := by
    change ‖z‖ * p < 3/2 at hz
    linarith
  have bound {r : ℝ} (hr : 0 < r) : 1/4*r + ‖z‖ * (p*r) ≤ 2*r := by
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right hd hr.le
  have coord {r : ℝ} (hr : 0 < r) {a b : ℂ} (ha : ‖a‖ ≤ 1/4*r) (hb : ‖b‖ ≤ p*r) :
      ‖a + z*b‖ ≤ 2*r := by
    refine (norm_add_le ..).trans ?_
    rw [norm_mul]
    exact (add_le_add ha (mul_le_mul_of_nonneg_left hb (norm_nonneg z))).trans (bound hr)
  have rem {r : ℝ} (hr : 0 < r) {a b : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal (1/4*r))
      (hb : b ≤ ENNReal.ofReal (p*r)) :
      a + ENNReal.ofReal ‖z‖ * b ≤ ENNReal.ofReal (2*r) := by
    refine (add_le_add ha (mul_le_mul_of_nonneg_left hb zero_le)).trans ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg z), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (bound hr)
  obtain ⟨hs, hsym, hreg, hf, h₀⟩ := Mesh.line_norm (κ := s.κ) hh ht u v
    hu.1.2.1 hv.2.1 hu.1.2.2.1 hv.2.2.1 hu.1.2.2.2 hv.2.2.2 z
  refine ⟨⟨?_, hs, hsym, hreg⟩, ?_, coord (m_pos he) hu.2.2.1 hm,
    hf.trans (rem (f_pos he) hu.2.2.2.1 hne.2.1),
    h₀.trans (rem (z_pos he) hu.2.2.2.2 hne.2.2)⟩
  · simp only [Input.line, Input.diff, hu.1.1, hv.1, sub_self, smul_zero, add_zero]
  · change ‖u.g + z * (v.g-u.g) - (s.x:ℂ)‖ ≤ 2*s.q
    rw [add_sub_right_comm]
    exact coord (q_pos he) hu.2.1 hne.1

end ConformalQFT.Lattice.Moving.Stage
