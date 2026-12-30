import ConformalPhi4.BMSCauchySum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! B14 的有限绝对和估计对上确界和非负可数和的传递。
每个测试同时选择有限多个聚合物、基场、阶数与方向。 -/

open scoped ENNReal
open Finset
namespace ConformalPhi4.BMS
noncomputable section

def lineDisk (d : ℝ) := {z : ℂ | ‖z‖ * d < 3/2}

theorem lineDisk_open (d : ℝ) : IsOpen (lineDisk d) :=
  isOpen_lt (continuous_norm.mul continuous_const) continuous_const

private theorem rescale_sum {d M : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    {ι : Type} [Fintype ι] (f : ℂ → ι → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (fun z => f z i) (lineDisk d))
    (hM : ∀ z ∈ lineDisk d, ∑ i, ‖f z i‖ ≤ M) :
    ∑ i, ‖f 1 i - f 0 i‖ ≤ 4 * M * d := by
  let a : ℂ := d / 2
  let p (z : ℂ) := z / (d : ℂ) + 1/2
  have ha : ‖a‖ ≤ 1/4 := by
    simp [a, abs_of_pos hd]
    linarith
  have he (z : ℂ) (hz : ‖z‖ ≤ 1) : p z ∈ lineDisk d := by
    change ‖z / (d : ℂ) + 1/2‖ * d < 3/2
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (norm_add_le _ _) hd.le)
    rw [add_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
      div_mul_cancel₀ _ hd.ne']
    norm_num [norm_div]
    linarith
  have h := cauchy_line_lipschitz_sum (f := fun z => f (p z)) (u := -a) (v := a)
    (by rwa [norm_neg]) ha (M := M) (fun i =>
      (hf i).comp (by unfold p; fun_prop) (fun _ hz => he _ (le_of_lt hz)))
    (fun z hz => hM _ (he z hz))
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have e₁ : p a = 1 := by unfold p a; field_simp; ring
  have e₀ : p (-a) = 0 := by unfold p a; field_simp; ring
  rw [e₁, e₀, show a - -a = (d : ℂ) by unfold a; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd] at h
  exact h

/-- 在整个开圆盘同时受 A 控制的一族有限测试。 -/
structure LineTest (d : ℝ) (A : ℂ → ℝ≥0∞) where
  ι : Type
  [inst : Fintype ι]
  f : ℂ → ι → ℂ
  diff : ∀ i, DifferentiableOn ℂ (fun z => f z i) (lineDisk d)
  bd : ∀ z ∈ lineDisk d, ∑ i, ENNReal.ofReal ‖f z i‖ ≤ A z

attribute [instance] LineTest.inst

variable {d : ℝ} {A B : ℂ → ℝ≥0∞}

instance : Nonempty (LineTest d A) :=
  ⟨⟨Unit, fun _ _ => 0, fun _ => differentiableOn_const _, by simp⟩⟩

def LineTest.cost (t : LineTest d A) := ∑ i, ENNReal.ofReal ‖t.f 1 i - t.f 0 i‖

def probe (d : ℝ) (A : ℂ → ℝ≥0∞) : ℝ≥0∞ := ⨆ t : LineTest d A, t.cost

theorem probe_bound (hd : 0 < d) (hd' : d ≤ 1/2) {M : ℝ} (hm : 0 ≤ M)
    (hA : ∀ z ∈ lineDisk d, A z ≤ ENNReal.ofReal M) :
    probe d A ≤ ENNReal.ofReal (4 * M * d) := by
  refine iSup_le fun t => ?_
  unfold LineTest.cost
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply rescale_sum hd hd' t.f t.diff
  intro z hz
  have h := (t.bd z hz).trans (hA z hz)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hm).mp h

theorem probe_single {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (lineDisk d)) :
    ENNReal.ofReal ‖f 1 - f 0‖ ≤ probe d (fun z => ENNReal.ofReal ‖f z‖) := by
  let t : LineTest d (fun z => ENNReal.ofReal ‖f z‖) :=
    ⟨Unit, fun z _ => f z, fun _ => hf, by simp⟩
  simpa [LineTest.cost, t, probe] using (le_iSup (fun t : LineTest d (fun z => ENNReal.ofReal ‖f z‖) =>
    t.cost) t)

theorem line_scalar_bound {M : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hm : 0 ≤ M)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (lineDisk d)) (hM : ∀ z ∈ lineDisk d, ‖f z‖ ≤ M) :
    ‖f 1 - f 0‖ ≤ 4 * M * d := by
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * M * d)).mp
    ((probe_single hf).trans (probe_bound hd hd' hm fun z hz => ENNReal.ofReal_le_ofReal (hM z hz)))

theorem probe_mono (h : ∀ z, A z ≤ B z) : probe d A ≤ probe d B := by
  refine iSup_le fun t => ?_
  exact le_iSup (fun t : LineTest d B => t.cost)
    ⟨t.ι, t.f, t.diff, fun z hz => (t.bd z hz).trans (h z)⟩

theorem probe_add : probe d A + probe d B ≤ probe d (fun z => A z + B z) := by
  unfold probe
  apply ENNReal.iSup_add_iSup_le
  intro t u
  let v : LineTest d (fun z => A z + B z) :=
    ⟨t.ι ⊕ u.ι, fun z => Sum.elim (t.f z) (u.f z),
      by rintro (i|i); exact t.diff i; exact u.diff i, by
        intro z hz
        rw [Fintype.sum_sum_type]
        exact add_le_add (t.bd z hz) (u.bd z hz)⟩
  refine le_trans ?_ (le_iSup (fun t : LineTest d (fun z => A z + B z) => t.cost) v)
  change _ ≤ ∑ i : t.ι ⊕ u.ι, ENNReal.ofReal ‖v.f 1 i - v.f 0 i‖
  rw [Fintype.sum_sum_type]
  exact le_rfl

theorem probe_mul (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    c * probe d A ≤ probe d (fun z => c * A z) := by
  have he (x : ℂ) : ENNReal.ofReal ‖(c.toReal : ℂ) * x‖ = c * ENNReal.ofReal ‖x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
  rw [probe, ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  let v : LineTest d (fun z => c * A z) :=
    ⟨t.ι, fun z i => (c.toReal : ℂ) * t.f z i, fun i => (t.diff i).const_mul _, by
      intro z hz
      simp_rw [he]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (t.bd z hz) zero_le⟩
  refine le_trans ?_ (le_iSup (fun t : LineTest d (fun z => c * A z) => t.cost) v)
  simp only [LineTest.cost, v, ← mul_sub, he, mul_sum, le_refl]

theorem probe_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℝ≥0∞) :
    ∑ i ∈ S, probe d (f i) ≤ probe d (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (add_le_add le_rfl ih).trans probe_add

theorem probe_tsum {ι : Type*} (f : ι → ℂ → ℝ≥0∞) :
    ∑' i, probe d (f i) ≤ probe d (fun z => ∑' i, f i z) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun S => (probe_sum S f).trans (probe_mono fun _ => ENNReal.sum_le_tsum _)

end
end ConformalPhi4.BMS
