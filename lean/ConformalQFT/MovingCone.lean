import ConformalQFT.MovingEstimate
import ConformalQFT.MovingLine

/-! The expanding mass direction for the nonautonomous flow. Both
remainders are measured at the next scale when applying Cauchy's bound. -/
namespace ConformalQFT.Lattice.Moving.Stage
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

def Range (s : Stage) (G : ℝ) :=
  180 ≤ s.L ∧ s.ε ∈ Ioc (0:ℝ) (1/5) ∧ 0 < s.c ∧ 0 < s.e ∧
  0 < s.a ∧ s.b ∈ Ioo 0 G ∧ s.a*G ≤ 1/4 ∧ s.x ∈ Ioo 0 G

variable {s : Stage} {G N p : ℝ} {T : State → State} {u v : State}

namespace Range
variable (H : s.Range G)
include H

lemma large : (180:ℝ) ≤ s.L := by exact_mod_cast H.1
lemma hpos : 0 < s.h := mul_pos H.2.2.1 (Real.rpow_pos_of_pos H.2.2.2.2.2.2.2.1 _)
lemma tpos : 0 < s.t := Real.rpow_pos_of_pos (by linarith [H.large] : (0:ℝ) < s.L) _
lemma epos : 0 < s.e := H.2.2.2.1
lemma rate_mem : s.r ∈ Icc (3/4:ℝ) (5/4) :=
  rate_bounds H.2.2.2.2.1 H.2.2.2.2.2.1 H.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2
lemma rpos : 0 < s.r := (by norm_num : (0:ℝ) < 3/4).trans_le H.rate_mem.1
lemma npos : 0 < s.next.e := mul_pos H.epos H.rpos
lemma mult : s.multiplier ∈ Icc (4:ℝ) (2*(s.L:ℝ)^2) :=
  mass_factor H.large H.2.1 H.rate_mem
lemma gain_mem : s.gain ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb,hG,hx⟩ := H.2.2.2.2
  obtain ⟨_,hg,hh⟩ := factor_gap ha hb hG hx
  exact ⟨hg,sub_nonneg.mp ((by have := hb.1; have := hx.1; positivity : 0 ≤ s.a*(s.b+s.x)/4).trans hh)⟩
lemma loss_mem : s.loss ∈ Icc (0:ℝ) (1/64) := by
  have hl : (1:ℝ) ≤ s.L := by linarith [H.large]
  have hj : spacing s.L s.k ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold spacing; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hl)⟩
  unfold loss
  constructor <;> linarith [H.gain_mem.1,H.gain_mem.2,hj.1,hj.2]

lemma slope_eq : ‖(s.slope:ℂ)‖ * s.q = s.gain * s.next.q := by
  have hr : 0 < s.r^(3/2:ℝ) := Real.rpow_pos_of_pos H.rpos _
  have hs : 0 ≤ s.slope := by
    rw [← zero_mul (s.r^(3/2:ℝ))]
    exact (le_div_iff₀ hr).mp H.gain_mem.1
  change ‖(s.slope:ℂ)‖ * s.q = s.slope/s.r^(3/2:ℝ) * (s.e*s.r)^(3/2:ℝ)
  rw [Complex.norm_real,Real.norm_of_nonneg hs,Real.mul_rpow H.epos.le H.rpos.le]
  rw [mul_comm (s.e^_),← mul_assoc,div_mul_cancel₀ _ hr.ne']

lemma mass_eq (u w : State) :
    s.next.mass w - s.multiplier*s.mass u = (s.massError u w).re / s.next.m := by
  have hr := Real.rpow_pos_of_pos H.rpos (2-ηB)
  have he := m_pos H.epos
  simp only [mass,massError,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,sub_div]
  congr 1
  change s.rateM / s.r^(2-ηB) * (u.m.re / s.m) = s.rateM * u.m.re / (s.e*s.r)^(2-ηB)
  rw [Real.mul_rpow H.epos.le H.rpos.le,div_mul_div_comm,mul_comm (s.r^_)]

end Range

theorem growth (H : s.Range G) (hT : s.Estimates N T) (hu : s.Ball 2 u) :
    ‖(T u).g-(s.next.x:ℂ)‖ / s.next.q ≤ s.gain * (‖u.g-(s.x:ℂ)‖ / s.q) + s.loss ∧
    |s.next.mass (T u) - s.multiplier*s.mass u| ≤ 1/64 := by
  obtain ⟨_,_,hg,_,hm,_⟩ := hT.1 u hu
  have hp := q_pos H.epos
  have hp' := q_pos H.npos
  constructor
  · rw [div_le_iff₀ hp',add_mul]
    have hlin : s.gain * (‖u.g-(s.x:ℂ)‖ / s.q) * s.next.q =
        ‖(s.slope:ℂ)*(u.g-(s.x:ℂ))‖ := by
      rw [norm_mul,mul_right_comm,← H.slope_eq,mul_assoc,mul_div_cancel₀ _ hp.ne']
    rw [hlin,add_comm]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hg le_rfl)
  · rw [H.mass_eq,abs_div,abs_of_pos (m_pos H.npos),div_le_iff₀ (m_pos H.npos)]
    exact (Complex.abs_re_le_norm _).trans hm

private theorem error_diff (H : s.Range G) (hT : s.Estimates N T) (hp : 0 < p)
    (hp' : p ≤ 1/2) (hu : s.Ball (1/4) u) (hv : s.Ball (1/4) v) (hne : s.Near p u v)
    (hm : ‖v.m-u.m‖ ≤ p*s.m) :
    ‖s.quarticError v (T v) - s.quarticError u (T u)‖ ≤ 4*(s.loss*s.next.q)*p ∧
    ‖s.massError v (T v) - s.massError u (T u)‖ ≤ 4*(1/64*s.next.m)*p ∧
    s.next.RBall (p/16) ((T v).R-(T u).R) := by
  let w := v.diff u
  let I := u.line w
  let R := fun z => (T (I z)).R
  have hall (z : ℂ) (hz : z ∈ lineDisk p) : s.Ball 2 (I z) :=
    line_ball H.hpos H.tpos H.epos hu hv.1 hp hne hm z hz
  have hb (z) (hz : z ∈ lineDisk p) := hT.1 (I z) (hall z hz)
  obtain ⟨hg,hμ,hR⟩ := hT.2 u w (lineDisk_open p) hall
  have hleft : I 0 = u := Input.line_zero ..
  have hright : I 1 = v := Input.line_diff ..
  have hdg : DifferentiableOn ℂ (fun z => s.quarticError (I z) (T (I z))) (lineDisk p) := by
    have h : DifferentiableOn ℂ (fun z => (I z).g) (lineDisk p) := by
      simp only [I,Input.line]; fun_prop
    exact (hg.differentiableOn.sub_const _).sub ((h.sub_const _).const_mul _)
  have hdm : DifferentiableOn ℂ (fun z => s.massError (I z) (T (I z))) (lineDisk p) := by
    have h : DifferentiableOn ℂ (fun z => (I z).m) (lineDisk p) := by
      simp only [I,Input.line]; fun_prop
    exact hμ.differentiableOn.sub (h.const_mul _)
  have h₁ := line_scalar_bound hp hp' (mul_nonneg H.loss_mem.1 (q_pos H.npos).le)
    hdg (fun z hz => (hb z hz).2.2.1)
  have h₂ := line_scalar_bound hp hp' (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/64) (m_pos H.npos).le)
    hdm (fun z hz => (hb z hz).2.2.2.2.1)
  rw [hright,hleft] at h₁ h₂
  refine ⟨h₁,h₂,?_⟩
  have h₀ : 0 ∈ lineDisk p := by simp [lineDisk]
  have h₁' : 1 ∈ lineDisk p := by simp [lineDisk]; linarith
  have hreg (z) (hz : z ∈ lineDisk p) (X) (hx : IsPoly s.L 0 X) : ContDiff ℝ 10 (R z X) :=
    ((hb z hz).1.2.2.2 X hx).smooth
  have h := cauchy_both (R := R) (h := s.next.h) (t := s.next.t) (κ := s.κ)
    hp hp' (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/64) (f_pos H.npos).le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/64) (z_pos H.npos).le)
    (hreg _ h₀) (hreg _ h₁') hR (fun z hz => (hb z hz).2.1.1) (fun z hz => (hb z hz).2.1.2)
  unfold R at h
  rw [hright,hleft,show 4*(1/64*s.next.f)*p = p/16*s.next.f by ring,
    show 4*(1/64*s.next.z)*p = p/16*s.next.z by ring] at h
  exact h

theorem cone (H : s.Range G) (hT : s.Estimates N T)
    (hu : s.Ball (1/4) u) (hv : s.Ball (1/4) v)
    (hru : u.IsReal s.L 0) (hrv : v.IsReal s.L 0)
    (hne : s.Near |s.mass v - s.mass u| u v) (hp : 0 < |s.mass v - s.mass u|) :
    let p := |s.mass v - s.mass u|
    let p' := |s.next.mass (T v) - s.next.mass (T u)|
    3*p ≤ p' ∧ p' ≤ (2*(s.L:ℝ)^2 + 1)*p ∧ s.next.Near p' (T u) (T v) := by
  intro p p'
  have hhalf : p ≤ 1/2 := (abs_sub ..).trans (by
    linarith only [abs_mass_le H.epos hv,abs_mass_le H.epos hu])
  obtain ⟨hg,hm,hR⟩ := error_diff H hT hp hhalf hu hv hne (norm_gap H.epos hru hrv).le
  have hde : |(s.next.mass (T v) - s.next.mass (T u)) - s.multiplier*(s.mass v-s.mass u)| ≤ p/16 := by
    rw [mul_sub,sub_sub_sub_comm,H.mass_eq,H.mass_eq,← sub_div,← Complex.sub_re,
      abs_div,abs_of_pos (m_pos H.npos),div_le_iff₀ (m_pos H.npos)]
    exact (Complex.abs_re_le_norm _).trans (hm.trans_eq (by ring))
  have hmult : 0 ≤ s.multiplier := le_trans (by norm_num) H.mult.1
  have hgap : |p' - s.multiplier*p| ≤ p/16 := by
    have hh := (abs_abs_sub_abs_le _ _).trans hde
    rw [abs_mul,abs_of_nonneg hmult] at hh
    exact hh
  have hlo : 3*p ≤ p' := by
    linarith only [(abs_le.mp hgap).1,mul_le_mul_of_nonneg_right H.mult.1 hp.le,hp]
  have hhi : p' ≤ (2*(s.L:ℝ)^2+1)*p := by
    linarith only [(abs_le.mp hgap).2,mul_le_mul_of_nonneg_right H.mult.2 hp.le,hp]
  refine ⟨hlo,hhi,?_,hR.mono H.npos (by linarith)⟩
  have hlin : ‖(s.slope:ℂ)*(v.g-u.g)‖ ≤ p*s.next.q := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left hne.1 (norm_nonneg _)).trans ?_
    rw [mul_left_comm, H.slope_eq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (q_pos H.npos).le H.gain_mem.2) hp.le
  have heq : (T v).g - (T u).g =
      s.quarticError v (T v) - s.quarticError u (T u) + (s.slope:ℂ)*(v.g-u.g) := by
    unfold quarticError; ring
  rw [heq]
  refine (norm_add_le ..).trans ((add_le_add hg hlin).trans ?_)
  rw [show 4*(s.loss*s.next.q)*p + p*s.next.q = (4*s.loss+1)*p*s.next.q by ring]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (by linarith [H.loss_mem.2] : 4*s.loss+1 ≤ 3) hp.le).trans hlo) (q_pos H.npos).le

end
end ConformalQFT.Lattice.Moving.Stage
