import ConformalPhi4.UV.Marked.Holes
import ConformalPhi4.UV.Bulk.EndData

/-! 用 Tracks 比较归一化坐标中的完整 K。Q 使用双局部项的
九阶混合范数界，余项使用轨道距离。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Coupling
open scoped ENNReal
set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {A : D.Dynamics P e} {g μ : ℝ} {J : O.S.rg.Shell}
  {X : Finset Blk}

lemma input_heq {s r : RG} (h : s = r) (z : s.Point) :
    HEq (r.input (Transport.point h z)) (s.input z) := by subst r; rfl

def separation (O : Orbit P e) (A : D.Dynamics P e) (g μ : ℝ) (k : ℕ) (d : ℝ) :=
  ‖(O.x k).g - (A.input g μ k).g‖ ≤ d ∧
  ‖(O.x k).m - (A.input g μ k).m‖ ≤ d ∧
  ‖(O.x k).w.data - (A.input g μ k).w.data‖ ≤ d ∧
  ∀ X, IsPoly P.L 0 X → fieldNorm O.S.rg.h P.κ (fun ψ : Space X => (O.x k).R X ψ - (A.input g μ k).R X ψ) ≤
    ENNReal.ofReal d

lemma rem_le (O : Orbit P e) (R : O.S.rg.Rem) (hx : IsPoly P.L 0 X) :
    fieldNorm O.S.rg.h P.κ (R.val X) ≤ ENNReal.ofReal (‖R‖/e^2) := by
  have he := O.S.sm.range.1
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  have h : ENNReal.ofReal ‖R‖ =
      max (ENNReal.ofReal (e ^ 2) * globalFieldNorm P.L 0 0 O.S.rg.h P.κ R.val)
        (globalZeroNorm P.L 0 0 O.S.rg.t R.val) := O.S.rg.norm_rem R
  rw [mul_comm,h]
  exact (mul_le_mul_of_nonneg_left (le_polymerNorm P.odd.pos le_rfl hx
    (fun Y => fieldNorm O.S.rg.h P.κ (R.val Y))) zero_le).trans (le_max_left _ _)

theorem separated (ht : Tracks O A g μ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ k in atTop, separation O A g μ k d := by
  obtain ⟨he,hl⟩ := ht
  have hu (c : ℝ) := (hl.mul_const c).eventually_le_const (by simpa using hd : 0*c < d)
  have hv := ((hl.mul_const O.S.rg.r).div_const (e^2)).eventually_le_const
    (by simpa using hd : 0*O.S.rg.r/e^2 < d)
  filter_upwards [hu O.S.rg.a,hu O.S.rg.b,hu O.S.rg.cw,hv] with k ha hb hc hr
  let z := Transport.point he (A.path g μ k)
  have hz : A.input g μ k = O.S.rg.input z := (eq_of_heq (input_heq he (A.path g μ k))).symm
  have hh := O.S.rg.coord (O.u k-z)
  unfold separation
  erw [hz]
  refine ⟨?_,?_,?_,fun X hx => ?_⟩
  · change ‖((O.S.gbar:ℂ)+(O.u k).1)-((O.S.gbar:ℂ)+z.1)‖ ≤ _
    rw [add_sub_add_left_eq_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hh.1.trans ha
  · change ‖((O.u k).2.1:ℂ)-z.2.1‖ ≤ _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hh.2.1.trans hb
  · change ‖(toWeighted _).data - (toWeighted _).data‖ ≤ _
    rw [toWeighted_data,toWeighted_data]
    exact hh.2.2.2.trans hc
  have hb' : ‖(O.u k-z).2.2.1‖/e^2 ≤ d :=
    (div_le_div_of_nonneg_right hh.2.2.1 (sq_nonneg _)).trans hr
  exact (rem_le O (O.u k-z).2.2.1 hx).trans (ENNReal.ofReal_le_ofReal hb')

lemma near_params (ht : Tracks O A g μ) (hc : A.Critical g μ) (he : P.A*e ≤ 1)
    (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    ∃ b ≥ (1:ℝ), ∀ d > (0:ℝ), ∀ᶠ k in atTop,
      Bulk.Bilocal.Data O (O.J k) J (O.x k).g (O.x k).m (A.input g μ k).g (A.input g μ k).m
        (O.x k).w (A.input g μ k).w b d := by
  let b := max (max (1+P.A) (N.U*(1+N.W))) (P.coeff*e + e + 1)
  have h₁ : 1+P.A ≤ b := (le_max_left ..).trans (le_max_left ..)
  have h₂ : N.U*(1+N.W) ≤ b := (le_max_right ..).trans (le_max_left ..)
  have hb : 1 ≤ b := (le_add_of_nonneg_right P.Ap.le).trans h₁
  have hA := (le_add_of_nonneg_left zero_le_one).trans h₁
  have hB : P.coeff*e + e + 1 ≤ b := le_max_right ..
  have hp := mul_pos P.coeff_pos O.S.sm.range.1
  refine ⟨b,hb,fun d hd => ?_⟩
  filter_upwards [separated ht (lt_min hd one_pos),Bulk.Bilocal.cov_pair hj hg h₂ hb hd]
    with k hk hcov
  have near (x y : ℂ) (h : ‖x-y‖ ≤ min d 1) (h' : ‖x‖ + 1 ≤ b) : Bulk.Near b d x y := by
    refine ⟨by linarith,(norm_le_norm_sub_add y x).trans ?_,
      (h.trans (min_le_left ..)).trans (le_mul_of_one_le_left hd.le hb)⟩
    rw [norm_sub_rev]
    linarith [h.trans (min_le_right ..)]
  refine ⟨near _ _ hk.1 ?_,near _ _ hk.2.1 ?_,hcov,fun p => ?_,
    Bulk.finite O k,hc.finite k,O.coupling6 he k,?_⟩
  · rw [O.xg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ((half_pos O.S.pos).trans_le (O.good k).lo)]
    linarith only [hB,O.S.sm.range.1,(O.good k).hi]
  · rw [O.xm,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hB,O.m_bound k,hp]
  · exact ⟨((O.x k).w.norm_data_le p).trans ((O.adm k).kernels.trans hA),
      ((A.input g μ k).w.norm_data_le p).trans ((hc.adm k).kernels.trans hA),
      (norm_le_pi_norm ((O.x k).w.data - (A.input g μ k).w.data) p).trans
        ((hk.2.2.1.trans (min_le_left ..)).trans (le_mul_of_one_le_left hd.le hb))⟩
  rw [hj.center]; exact hc.couplings he k

lemma q_large {X : Finset Blk} (hx : 2 < X.card)
    (L : ℕ) (g m : ℂ) (C : E3 → ℝ) (w : WeightedKernels) :
    Bulk.Bilocal.weighted (X := X) L 0 g m C w = 0 := by
  funext φ
  simp [Bulk.Bilocal.weighted,localQ,tX_empty hx]

theorem bulk_distance (ht : Tracks O A g μ) (hc : A.Critical g μ) (he : P.A*e ≤ 1)
    (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) (hJ : J.D.C = A.J.D.C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ X, IsPoly P.L 0 X → ∀ φ : Space X,
      ‖stepInputK P.L 0 (O.J k).D.C (O.x k) X φ - A.bulkInput g μ k X φ‖ ≤
        δ * largeReg P.κ φ := by
  obtain ⟨b,hb,h⟩ := near_params ht hc he hj hg
  let C := Bulk.Bilocal.weightCost O b
  have hC : 0 ≤ C := Bulk.Bilocal.weightCost_nn O (zero_le_one.trans hb)
  let d := δ/(C+1)
  have hd : 0 < d := div_pos hδ (by positivity)
  filter_upwards [h d hd,separated ht hd] with k hk hu X hx φ
  let f := Bulk.Bilocal.weighted (X := X) P.L 0 (O.x k).g (O.x k).m (O.J k).D.C (O.x k).w
  let v := Bulk.Bilocal.weighted (X := X) P.L 0 (A.input g μ k).g (A.input g μ k).m J.D.C (A.input g μ k).w
  have hv (F : Space X → ℂ) (c : ℝ) (h : 0 ≤ c) (h₀ : fieldNorm O.S.rg.h P.κ F ≤ ENNReal.ofReal c) :
      ‖F φ‖ ≤ c * largeReg P.κ φ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h (show 0 ≤ largeReg P.κ φ from (Real.exp_pos _).le))).mp
    rw [ENNReal.ofReal_mul h]
    exact (Bulk.value_le _ _ _).trans ((fieldJet_le_fieldNorm_mul _ _ _ _).trans
      (mul_le_mul_of_nonneg_right h₀ zero_le))
  have hq : ‖(f-v) φ‖ ≤ C*d * largeReg P.κ φ := by
    by_cases hn : X.card ≤ 2
    · exact hv (f-v) (C*d) (by positivity) (Bulk.Bilocal.estimate_pair hk hd.le (zero_le_one.trans hb) hx hn)
    unfold f v
    rw [q_large (lt_of_not_ge hn),q_large (lt_of_not_ge hn),sub_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have heq : stepInputK P.L 0 (O.J k).D.C (O.x k) X φ - A.bulkInput g μ k X φ =
      (f-v) φ + (fun ψ : Space X => (O.x k).R X ψ - (A.input g μ k).R X ψ) φ := by
    unfold f v
    rw [hJ]
    exact add_sub_add_comm ..
  rw [heq]
  refine (norm_add_le ..).trans ((add_le_add hq (hv _ _ hd.le (hu.2.2.2 X hx))).trans_eq ?_)
  rw [← add_mul,← add_one_mul]
  unfold d
  rw [mul_div_cancel₀ _ (by positivity)]

end
end ConformalPhi4.Flow.FC.UV.Marked
