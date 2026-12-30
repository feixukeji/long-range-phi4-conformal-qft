import ConformalPhi4.UV.Bulk.WeightedQ
import ConformalPhi4.UV.Bulk.Sections

/-! 出射的复耦合、核及 Wick 数据。先由四分之一盒留出质量和四次项的余量，
再用读数比较把参考侧放回 B3 的适用范围。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

namespace Bilocal

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {b d : ℝ}

abbrev next (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) := J.out (O.u k)

lemma next_formula (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) :
    let q := (((P.L:ℝ) ^ (3-4*scalingDimension ε):ℝ):ℂ)
    let r := (((P.L:ℝ) ^ (3-2*scalingDimension ε):ℝ):ℂ)
    let x := O.x k
    (next O I k).g = q*x.g - 36*(powInt O I 2:ℂ)*(q*x.g)^2 - q*total O I k 0 ∧
    (next O I k).m = r*x.m - 48*(powInt O I 3:ℂ)*(q*x.g)^2 - r*total O I k 1 -
      6*(I.D.cov.Cp 0:ℂ)*(q*total O I k 0) := by
  have hd : -(2*scalingDimension ε) = -(3-ε)/2 := by unfold scalingDimension; ring
  simp only [total,coef,stepRCoef,← hd]
  exact ⟨rfl,rfl⟩

lemma next_close (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    Close (fun k => (next O (O.J k) k).g) (fun k => (next O J k).g) ∧
    Close (fun k => (next O (O.J k) k).m) (fun k => (next O J k).m) := by
  let q := (((P.L:ℝ) ^ (3-4*scalingDimension ε):ℝ):ℂ)
  let r := (((P.L:ℝ) ^ (3-2*scalingDimension ε):ℝ):ℂ)
  have h₀ := total_close h hj hg (i := 0) (.inl rfl)
  have h₁ := total_close h hj hg (i := 1) (.inr rfl)
  have hu := (g_close O).pair ((pow_close hj hg 2).pair h₀)
  have hv := (m_close O).pair ((pow_close hj hg 3).pair
    ((g_close O).pair (h₁.pair ((cp_close hj hg).pair h₀))))
  simp_rw [fun I k => (next_formula O I k).1,fun I k => (next_formula O I k).2]
  have gt := hu.map (f := fun z => q*z.1 - 36*(z.2.1:ℂ)*(q*z.1)^2 - q*z.2.2) (by fun_prop)
  have mt := hv.map (f := fun z => r*z.1 - 48*(z.2.1:ℂ)*(q*z.2.2.1)^2 - r*z.2.2.2.1 -
      6*(z.2.2.2.2.1:ℂ)*(q*z.2.2.2.2.2)) (by fun_prop)
  dsimp only [q,r] at gt mt
  exact ⟨gt,mt⟩

lemma next_in (O : Orbit P ε) (he : P.A * ε ≤ 1) (k : ℕ) :
    InCouplingRange P.A O.S.gbar (1/6) (next O (O.J k) k).g (next O (O.J k) k).m := by
  have h := O.coupling6 he (k+1)
  rw [O.step] at h
  exact h

lemma next_ref (h : Second O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (he : P.A * ε < 1) :
    ∀ᶠ k in atTop, InCouplingRange P.A O.S.gbar (1/6) (next O J k).g (next O J k).m := by
  obtain ⟨h₁,h₂⟩ := next_close h hj hg
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp h₁.diff).eventually_le_const O.S.rg.ap,
    (tendsto_zero_iff_norm_tendsto_zero.mp h₂.diff).eventually_le_const
      (margin_pos O he)] with k hk hm
  have hq : ‖(next O (O.J k) k).g - (O.S.gbar:ℂ)‖ ≤ O.S.rg.a := by
    have hv : ‖(O.x (k+1)).g - (O.S.gbar:ℂ)‖ ≤ O.S.rg.a := by
      rw [O.xg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Orbit.gk,add_sub_cancel_left]
      exact (O.S.rg.quartic_size O.S.scales.box ((O.crit.box _).trans (by norm_num))).1
    rw [O.step] at hv; exact hv
  constructor
  · rw [← sub_add_sub_cancel (next O J k).g (next O (O.J k) k).g]
    rw [norm_sub_rev] at hk
    exact (norm_add_le_of_le hk hq).trans ((two_mul O.S.rg.a).symm.le.trans O.S.scales.box.quartic)
  · have hm' : ‖(next O (O.J k) k).m‖ ≤ P.A * O.S.gbar ^ (2-1/64:ℝ) := by
      have h₃ := (O.adm (k+1)).couplings.2
      rw [O.step] at h₃; exact h₃
    rw [norm_sub_rev] at hm
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hm hm').trans_eq (by unfold margin; ring))

lemma next_finite (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) : FiniteKernel (next O I k).w :=
  (FiniteKernel.covariance (D := I.D) P.odd.pos I.hv).add
    ((Bulk.finite O k).dilate P.L1.le (scalingDimension ε))

lemma next_kernel (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hd : 0 < d) (hb : P.A+1 ≤ b) :
    ∀ᶠ k in atTop, KernelPair b d (next O (O.J k) k).w (next O J k).w := by
  obtain ⟨C,_,hc⟩ := hj.kernel hg
  have hb₀ : 0 < b := lt_of_lt_of_le (by linarith [P.Ap]) hb
  filter_upwards [(decay O C).eventually_le_const (lt_min one_pos (mul_pos hb₀ hd)),
    eventually_gt_atTop 0] with k hk hk' p
  have h₁ : ‖(next O (O.J k) k).w.data p‖ ≤ P.A := by
    have h₃ := ((O.x (k+1)).w.norm_data_le p).trans (O.adm (k+1)).kernels
    rw [O.step] at h₃; exact h₃
  have h₂ : ‖(next O (O.J k) k).w.data p - (next O J k).w.data p‖ ≤ min 1 (b*d) := by
    let v := (O.x k).w.dilate P.L (scalingDimension ε) P.L1.le
    change ‖((O.J k).v.data p + v.data p) - (J.v.data p + v.data p)‖ ≤ _
    rw [add_sub_add_right_eq_sub]
    exact (norm_le_pi_norm ((O.J k).v.data - J.v.data) p).trans ((hc k hk'.ne').trans hk)
  refine ⟨h₁.trans (by linarith),?_,h₂.trans (min_le_right ..)⟩
  have ha := h₂.trans (min_le_left ..)
  rw [norm_sub_rev] at ha
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ha h₁).trans (by linarith))

lemma cov_pair (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hb : N.U*(1+N.W) ≤ b) (hb' : 1 ≤ b) (hd : 0 < d) :
    ∀ᶠ k in atTop, CovPair b d (O.J k).D.cov.C J.D.cov.C := by
  filter_upwards [(decay O (N.U*(1+N.W))).eventually_le_const
    (mul_pos (zero_lt_one.trans_le hb') hd),eventually_gt_atTop 0] with k hk hk' y
  have h := hj.covariance hg hk'.ne'
  exact ⟨Near.ofReal ((h.C_le true _).trans hb) ((h.C_le false _).trans hb) ((h.nC _).trans hk),
    (h.C_sub true _).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _)),
    (h.C_sub false _).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _)),
    (h.nCs _).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))⟩

end Bilocal

end
end ConformalPhi4.Flow.FC.UV.Bulk
