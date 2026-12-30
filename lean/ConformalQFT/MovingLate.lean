import ConformalQFT.MovingCompare

/-! Return to a nonmoving field radius after entry into the fixed
quarter box. No uniform bound on the time of entry is needed. -/
namespace ConformalQFT.Lattice.Moving.System
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000

def late (w : System) (k : ℕ) : Stage :=
  ⟨w.F,w.L,w.ε,w.κ,w.c,k,fixed w.F w.L w.ε,w.ε⟩

variable {w : System} {G g m : ℝ}

theorem Tuned.late_ball (h : w.Tuned g m) (hr : ∀ j, (w.stage g j).Range G)
    (hx : Tendsto (reference w.F w.L w.ε g) atTop (𝓝 (fixed w.F w.L w.ε)))
    (he : Tendsto (weight w.F w.L w.ε g) atTop (𝓝 w.ε)) :
    ∀ᶠ k : ℕ in atTop, (w.late k).Ball (1/4) (w.run g m k) := by
  let b := fixed w.F w.L w.ε
  have hb : 0 < b := (hr 0).2.2.2.2.2.1.1
  have hc : 0 < w.c := (hr 0).2.2.1
  have hε : 0 < w.ε := (hr 0).2.1.1
  have hf (p : ℝ) : ∀ᶠ k : ℕ in atTop, (w.stage g k).e^p ≤ 2*w.ε^p := by
    have h' := he.rpow_const (p := p) (Or.inl hε.ne')
    exact h'.eventually_le_const (by linarith [Real.rpow_pos_of_pos hε p])
  have hshift : ∀ᶠ k : ℕ in atTop, |(w.stage g k).x-b| ≤ 1/8*w.ε^(3/2:ℝ) := by
    have h' := (hx.sub_const b).abs
    rw [show fixed w.F w.L w.ε = b from rfl,sub_self,abs_zero] at h'
    exact h'.eventually_le_const (by positivity)
  have ha : 0 < activityRadius w.c b := mul_pos hc (Real.rpow_pos_of_pos hb _)
  have hratio : ∀ᶠ k : ℕ in atTop, (activityRadius w.c b / (w.stage g k).h)^10 ≤ 2 := by
    have h' : Tendsto (fun k => (w.stage g k).h) atTop (𝓝 (activityRadius w.c b)) :=
      (hx.rpow_const (Or.inl hb.ne')).const_mul w.c
    have h'' := ((tendsto_const_nhds (x := activityRadius w.c b)).div h' ha.ne').pow 10
    rw [div_self ha.ne',one_pow] at h''
    exact h''.eventually_le_const one_lt_two
  filter_upwards [hf (3/2),hf (2-ηB),hf (rB-2),hf rB,hshift,hratio]
    with k hq hm hfield hz hd hh
  obtain ⟨_,hu,hg,hR⟩ := h k
  let s := w.stage g k
  let t := w.late k
  let u := w.run g m k
  have hv : ‖(s.x:ℂ)-t.x‖ ≤ 1/8*t.q := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hd
  have hq' : s.q ≤ 2*t.q := hq
  have hm' : s.m ≤ 2*t.m := hm
  have hf' : s.f ≤ 2*t.f := hfield
  have hz' : s.z ≤ 2*t.z := hz
  have hp : 0 < t.q := Stage.q_pos hε
  have hp' : 0 < t.f := Stage.f_pos hε
  have hp'' : 0 < t.z := Stage.z_pos hε
  refine ⟨hu.1,?_,hu.2.2.1.trans (by change 1/8*s.m ≤ 1/4*t.m; linarith only [hm']),
    ?_,hR.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (s.x:ℂ) _).trans ((add_le_add hg hv).trans ?_)
    change 1/32*s.q + 1/8*t.q ≤ 1/4*t.q
    linarith only [hp,hq']
  · have h₂ : max 1 ((t.h/s.h)^10) ≤ 2 := max_le one_le_two hh
    refine (global_radius 10 w.L 0 0 w.κ (hr k).hpos ha u.R).trans
      ((mul_le_mul (ENNReal.ofReal_le_ofReal h₂) hR.1 zero_le zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    change 2*(1/64*s.f) ≤ 1/4*t.f
    linarith only [hp',hf']
  · change 1/64*s.z ≤ 1/4*t.z
    linarith only [hp'',hz']

end
end ConformalQFT.Lattice.Moving.System
