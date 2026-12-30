import ConformalQFT.MeshAdvance
import ConformalQFT.MeshWindow
import ConformalQFT.MeshLine
import ConformalQFT.MeshCauchy
import ConformalPhi4.BMSBudget

/-! Coordinates for the moving boxes. The three kernel components are
fixed by the scale and do not vary with either bare coupling. Only the
radius of the large-field norm changes during the iteration. -/
namespace ConformalQFT.Lattice.Moving
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open BMS.Order.StepReg
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

abbrev State := Input 6 (by decide)
abbrev Rem := RemainderData 6 (by decide)

structure Stage where
  F : ℝ → ℝ
  L : ℕ
  ε : ℝ
  κ : ℝ
  c : ℝ
  k : ℕ
  x : ℝ
  e : ℝ

namespace Stage

def follow (s : Stage) (r : ℝ) : Stage :=
  {s with k := s.k+1, x := s.x*r, e := s.e*r}

abbrev h (s : Stage) := activityRadius s.c s.x
abbrev t (s : Stage) := referenceRadius s.L s.ε
abbrev q (s : Stage) := s.e^(3/2:ℝ)
abbrev m (s : Stage) := s.e^(2-ηB)
abbrev f (s : Stage) := s.e^(rB-2)
abbrev z (s : Stage) := s.e^rB
abbrev fld (s : Stage) (R : Rem) := BMS.Order.globalFieldNorm 10 s.L 0 0 s.h s.κ R
abbrev origin (s : Stage) (R : Rem) := BMS.Order.globalZeroNorm 10 s.L 0 0 s.t R
abbrev kernel (s : Stage) := orbitKernel s.F (power s.ε) s.L s.k

def Regular (s : Stage) (u : State) :=
  u.w = s.kernel ∧ SupportedOnPolymers s.L 0 u.R ∧ RemainderSymmetry s.L 0 u.R ∧
    ∀ X, IsPoly s.L 0 X → Reg 10 (u.R X)

def RBall (s : Stage) (a : ℝ) (R : Rem) :=
  s.fld R ≤ ENNReal.ofReal (a*s.f) ∧ s.origin R ≤ ENNReal.ofReal (a*s.z)

def Ball (s : Stage) (a : ℝ) (u : State) :=
  s.Regular u ∧ ‖u.g-(s.x:ℂ)‖ ≤ a*s.q ∧ ‖u.m‖ ≤ a*s.m ∧ s.RBall a u.R

def Near (s : Stage) (a : ℝ) (u v : State) :=
  ‖v.g-u.g‖ ≤ a*s.q ∧ s.RBall a (v.R-u.R)

def mass (s : Stage) (u : State) := u.m.re / s.m

variable {s : Stage} {u v : State} {a b H : ℝ}

lemma q_pos (he : 0 < s.e) : 0 < s.q := Real.rpow_pos_of_pos he _
lemma m_pos (he : 0 < s.e) : 0 < s.m := Real.rpow_pos_of_pos he _
lemma f_pos (he : 0 < s.e) : 0 < s.f := Real.rpow_pos_of_pos he _
lemma z_pos (he : 0 < s.e) : 0 < s.z := Real.rpow_pos_of_pos he _

lemma RBall.mono {R : Rem} (h : s.RBall a R) (he : 0 < s.e) (hab : a ≤ b) : s.RBall b R :=
  ⟨h.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hab (f_pos he).le)),
    h.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hab (z_pos he).le))⟩

lemma Near.mono (h : s.Near a u v) (he : 0 < s.e) (hab : a ≤ b) : s.Near b u v :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hab (q_pos he).le),h.2.mono he hab⟩

lemma Ball.mono (h : s.Ball a u) (he : 0 < s.e) (hab : a ≤ b) : s.Ball b u :=
  ⟨h.1,h.2.1.trans (mul_le_mul_of_nonneg_right hab (q_pos he).le),
    h.2.2.1.trans (mul_le_mul_of_nonneg_right hab (m_pos he).le),h.2.2.2.mono he hab⟩

lemma norm_mass (he : 0 < s.e) (hu : u.IsReal s.L 0) : ‖u.m‖ = |s.mass u| * s.m := by
  have hp := m_pos he
  have h : (↑u.m.re:ℂ) = u.m := Complex.ext rfl (by rw [Complex.ofReal_im,hu.2.1])
  rw [mass,abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne',← Real.norm_eq_abs,
    ← Complex.norm_real,h]

lemma norm_gap (he : 0 < s.e) (hu : u.IsReal s.L 0) (hv : v.IsReal s.L 0) :
    ‖v.m-u.m‖ = |s.mass v - s.mass u| * s.m := by
  have hp := m_pos he
  have h : (↑(v.m.re-u.m.re):ℂ) = v.m-u.m :=
    Complex.ext (by simp) (by simp [hu.2.1,hv.2.1])
  rw [mass,mass,← sub_div,abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne',
    ← Real.norm_eq_abs,← Complex.norm_real,h]

lemma abs_mass_le (he : 0 < s.e) (h : s.Ball a u) : |s.mass u| ≤ a := by
  rw [mass,abs_div,abs_of_pos (m_pos he),div_le_iff₀ (m_pos he)]
  exact (Complex.abs_re_le_norm _).trans h.2.2.1

lemma bare_regular (s : Stage) (hk : s.k = 0) (g m : ℂ) :
    s.Regular (bare 6 (by decide) g m) := by
  refine ⟨?_,fun _ _ _ => rfl,⟨fun _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩,fun _ _ => Reg.const _⟩
  funext p z
  simp [bare,kernel,hk,orbitKernel]

lemma zero_RBall (s : Stage) (a : ℝ) : s.RBall a 0 := by
  simp [RBall,fld,origin,BMS.Order.globalFieldNorm,BMS.Order.globalZeroNorm,polymerNorm,
    BMS.Order.fieldNorm,BMS.Order.zeroFieldNorm,BMS.Order.fieldJet,sharp]

private lemma compare_power (hH : 1 ≤ H) (hx : s.x ∈ Ioc (0:ℝ) 1) (he : 0 < s.e)
    (hhi : s.e ≤ H*s.x) {p t : ℝ} (hp : p ∈ Icc (0:ℝ) 3) (ht : t ≤ p) :
    2*s.e^p ≤ 2*H^3*s.x^t := by
  have hH' := zero_le_one.trans hH
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow he.le hhi hp.1).trans ?_) zero_le_two
  rw [Real.mul_rpow hH' hx.1.le]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 ht)
    (Real.rpow_nonneg hx.1.le _) (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le hH hp.2).trans_eq (by norm_num)

theorem ball_in_box {A : ℝ} (hH : 1 ≤ H) (hA : 2*H^3 ≤ A)
    (hx : s.x ∈ Ioc (0:ℝ) 1) (he : 0 < s.e) (hhi : s.e ≤ H*s.x)
    (hg : 2*s.q ≤ s.x/2) (hw : KernelBound (s.L^s.k) A s.kernel) (hu : s.Ball 2 u) :
    Contour.InBox 10 s.L s.k A s.κ s.ε s.c s.x ηB u := by
  have hp := fun {p t : ℝ} (h : p ∈ Icc (0:ℝ) 3) (ht : t ≤ p) =>
    (compare_power hH hx he hhi h ht).trans
      (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hx.1.le _))
  refine ⟨⟨hu.2.1.trans hg,hu.2.2.1.trans (hp ?_ ?_)⟩,hu.1.1.symm ▸ hw,hu.1.2.1,
    hu.1.2.2.2,hu.2.2.2.1.trans (ENNReal.ofReal_le_ofReal (hp ?_ ?_)),
    hu.2.2.2.2.trans (ENNReal.ofReal_le_ofReal (hp ?_ ?_))⟩ <;> norm_num [rB,ηB,Set.mem_Icc]

end Stage
end
end ConformalQFT.Lattice.Moving
