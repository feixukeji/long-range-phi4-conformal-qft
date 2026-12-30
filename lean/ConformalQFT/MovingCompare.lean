import ConformalQFT.MovingTuned

/-! Nearby bare quartics share a family of comparison boxes. In the
boxes centered on the larger coupling the smaller orbit uses a smaller
field radius. The centered deviation costs a uniformly small additional
amount at every depth. -/
namespace ConformalQFT.Lattice.Moving.System
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {w : System} {G N g g' m m' : ℝ}

theorem unique_tuned (hr : ∀ j, (w.stage g j).Range G)
    (ht : ∀ j, (w.stage g j).Estimates N (w.step j))
    (hu : w.Tuned g m) (hv : w.Tuned g m') : m' = m := by
  have h := initial_bound hr ht hu hv (hv.quarter hr)
  simpa only [sub_self,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] using h

lemma move_field {s t : Stage} (h₁ : s.L = t.L) (h₂ : s.κ = t.κ)
    (hh : 0 < s.h) (hh' : 0 < t.h) (h : t.h ≤ s.h) (R : Rem) :
    t.fld R ≤ s.fld R := by
  have hd := global_radius 10 t.L 0 0 t.κ hh hh' R
  rw [max_eq_left (pow_le_one₀ (by positivity) ((div_le_one hh).mpr h)),ENNReal.ofReal_one,
    one_mul] at hd
  unfold Stage.fld
  rw [h₁,h₂]
  exact hd

lemma lower_quarter (hr : ∀ j, (w.stage g j).Range G) (hr' : ∀ j, (w.stage g' j).Range G)
    (hg : g ∈ Ioo 0 G) (hg' : g' ∈ Ioo 0 G) (hle : g' ≤ g) (hv : w.Tuned g' m')
    (k : ℕ) (hx : (w.stage g k).x - (w.stage g' k).x ≤ 1/8*(w.stage g k).q) :
    (w.stage g k).Ball (1/4) (w.run g' m' k) := by
  let s := w.stage g' k
  let t := w.stage g k
  let v := w.run g' m' k
  have H := hr k
  have H' := hr' k
  have hx' : s.x ≤ t.x := (ratio_control H.2.2.2.2.1 H.2.2.2.2.2.1 H.2.2.2.2.2.2.1 hg' hg hle k).1
  have hε : 0 < w.ε := H.2.1.1
  have hb : 0 < fixed w.F w.L w.ε := H.2.2.2.2.2.1.1
  have he : s.e ≤ t.e :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx' hε.le) hb.le
  have hh : t.h ≤ s.h := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos H'.2.2.2.2.2.2.2.1 hx' (by norm_num)) H.2.2.1.le
  have hpow {p : ℝ} (hp : 0 ≤ p) : 1/8*s.e^p ≤ 1/4*t.e^p := by
    have hn : 0 ≤ s.e := H'.epos.le
    exact mul_le_mul (by norm_num) (Real.rpow_le_rpow hn he hp) (Real.rpow_nonneg hn _) (by norm_num)
  have hu := (hv k).2.1
  refine ⟨hu.1,?_,hu.2.2.1.trans (hpow (by norm_num [ηB])),
    (move_field (s := s) (t := t) rfl rfl H'.hpos H.hpos hh v.R).trans
      (hu.2.2.2.1.trans (ENNReal.ofReal_le_ofReal (hpow (by norm_num [rB,ηB])))),
    hu.2.2.2.2.trans (ENNReal.ofReal_le_ofReal (hpow (by norm_num [rB,ηB])))⟩
  have hq : s.q ≤ t.q := Real.rpow_le_rpow H'.epos.le he (by norm_num)
  have hdx : ‖(s.x:ℂ) - t.x‖ ≤ 1/8*t.q := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hx')]
    exact hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s.x:ℂ) _).trans ?_
  exact (add_le_add (hu.2.1.trans (mul_le_mul_of_nonneg_left hq (by norm_num))) hdx).trans_eq
    (by ring)

theorem nearby (hr : ∀ a ∈ Ioo 0 G, ∀ j, (w.stage a j).Range G)
    (hg : g ∈ Ioo 0 G) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (g,g), p.1 ∈ Ioo 0 G ∧ p.2 ∈ Ioo 0 G ∧
      (p.1 ≤ p.2 → ∀ m : ℝ, w.Tuned p.1 m →
        ∀ k, (w.stage p.2 k).Ball (1/4) (w.run p.1 m k)) := by
  let b := fixed w.F w.L w.ε
  let E := w.ε * min (g/2) b / b
  have H := hr g hg 0
  have hε : 0 < w.ε := H.2.1.1
  have hb : 0 < b := H.2.2.2.2.2.1.1
  have hgp := hg.1
  have hE : 0 < E := by unfold E; positivity
  have ht : Tendsto (fun p : ℝ × ℝ => (p.2/p.1-1)*G) (𝓝 (g,g)) (𝓝 0) := by
    have h : ContinuousAt (fun p : ℝ × ℝ => (p.2/p.1-1)*G) (g,g) := by
      fun_prop (disch := exact hgp.ne')
    simpa only [div_self hgp.ne',sub_self,zero_mul] using h.tendsto
  have ha : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (g,g)) (𝓝 g) := continuousAt_fst
  have ha' : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 (g,g)) (𝓝 g) := continuousAt_snd
  filter_upwards [ha (isOpen_Ioo.mem_nhds hg),ha' (isOpen_Ioo.mem_nhds hg),
    ha'.eventually_const_le (half_lt_self hgp),
    ht.eventually_le_const (by positivity : 0 < 1/8*E^(3/2:ℝ))] with p hp hp' hl hs
  refine ⟨hp,hp',fun hpp m htm k => lower_quarter (hr _ hp') (hr _ hp) hp' hp hpp htm k ?_⟩
  let x := (w.stage p.1 k).x
  let y := (w.stage p.2 k).x
  have hx : x ∈ Ioo 0 G := (hr _ hp k).2.2.2.2.2.2.2
  have hratio : y/x ≤ p.2/p.1 :=
    (ratio_control H.2.2.2.2.1 H.2.2.2.2.2.1 H.2.2.2.2.2.2.1 hp hp' hpp k).2
  have hlow : E ≤ (w.stage p.2 k).e := by
    have hleft : min (g/2) b ≤ y := (min_le_min hl le_rfl).trans
      (center_between H.2.2.2.2.1 H.2.2.2.2.2.1 H.2.2.2.2.2.2.1 hp' k).1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hleft hε.le) hb.le
  have hnn := sub_nonneg.mpr ((one_le_div hp.1).mpr hpp)
  calc
    y-x ≤ (p.2/p.1-1)*x := by linarith only [(div_le_iff₀ hx.1).mp hratio]
    _ ≤ (p.2/p.1-1)*G := mul_le_mul_of_nonneg_left hx.2.le hnn
    _ ≤ 1/8*E^(3/2:ℝ) := hs
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hE.le hlow (by norm_num)) (by norm_num)

theorem local_slope (hr : ∀ a ∈ Ioo 0 G, ∀ j, (w.stage a j).Range G)
    (ht : ∀ a ∈ Ioo 0 G, ∀ j, (w.stage a j).Estimates N (w.step j))
    {μ : ℝ → ℝ} (hu : ∀ a ∈ Ioo 0 G, w.Tuned a (μ a)) (hg : g ∈ Ioo 0 G) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (g,g), p.1 ≤ p.2 →
      |μ p.2 - μ p.1| ≤ (w.stage p.2 0).e^(1/2-ηB) * |p.2-p.1| := by
  filter_upwards [nearby hr hg] with p hp
  intro hle
  rw [abs_sub_comm,abs_sub_comm p.2]
  exact initial_bound (hr _ hp.2.1) (ht _ hp.2.1) (hu _ hp.2.1) (hu _ hp.1)
    (hp.2.2 hle _ (hu _ hp.1))

end
end ConformalQFT.Lattice.Moving.System
