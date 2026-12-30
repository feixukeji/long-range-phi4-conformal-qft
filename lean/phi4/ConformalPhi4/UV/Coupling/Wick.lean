import ConformalPhi4.UV.Coupling.Product
import ConformalPhi4.WardBulkLocalChange

/-! 改变单块 Wick 方差只需平移质量并乘一个常数。
对质量参数用 B3 和复圆盘估计，界与背景无关。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {l : Blk} {g m : ℂ} {a c h d : ℝ}
local notation "U" => Space (singleton l)

def massShift (g : ℂ) (a c : ℝ) : ℂ := -6 * g * ((a:ℂ)-c)
def vacShift (g m : ℂ) (a c : ℝ) : ℂ := m * ((a:ℂ)-c) - 3*g*((a:ℂ)-c)^2

lemma adjust (g m : ℂ) (a c : ℝ) (φ : U) :
    cellFactor g m a φ =
      Complex.exp (vacShift g m a c) * cellFactor g (m+massShift g a c) c φ := by
  let u := (⟨l,mem_singleton_self l⟩ : ↥({l} : Finset Blk))
  have he : (univ : Finset (↥({l} : Finset Blk))) = {u} := by
    ext x; simp [u,Subtype.ext_iff,mem_singleton.mp x.property]
  rw [cellFactor,cellFactor,← Complex.exp_add]
  congr 1
  simp only [potential,he,sum_singleton,Set.univ_inter]
  have hv : (∫ _y in cb u.val, vacShift g m a c) = vacShift g m a c := by
    simp [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,cb_vol]
  have ht := ((fieldHasTraces φ).1 u (zeroIndex 2)).1
  have hi : IntegrableOn (fun y => g * (wick4 c (fieldTrace φ u (zeroIndex 2) y) : ℂ) +
      (m+massShift g a c) * (wick2 c (fieldTrace φ u (zeroIndex 2) y) : ℂ)) (cb u.val) := by
    apply IntegrableOn.mono_set _ cb_sub_cube
    apply ContinuousOn.integrableOn_compact (cube_compact u.val.pos)
    unfold wick4 wick2
    fun_prop
  have hc : IntegrableOn (fun _ : E3 => vacShift g m a c) (cb u.val) :=
    integrableOn_const (by simp [cb_vol])
  rw [← hv,← sub_eq_add_neg,← integral_neg,← integral_sub hc hi]
  apply setIntegral_congr_fun (cb_meas _)
  intro y _
  simp only [wick4,wick2,massShift,vacShift]
  push_cast
  ring

def cellPath (g m : ℂ) (a c : ℝ) (z : ℂ) (φ : U) :=
  Complex.exp (z * vacShift g m a c) * cellFactor g (m + z * massShift g a c) c φ

lemma cellPath_entire (ht : TraceBound 6 (by decide) {l}) (g m : ℂ) (a c : ℝ) :
    EntireJet 9 (cellPath (l := l) g m a c) := by
  have hu := (cell_change ht g m 0 (massShift g a c) c).entire
  simp only [mul_zero,add_zero] at hu
  exact (EntireJet.scalar (by fun_prop : Differentiable ℂ (fun z => Complex.exp
    (z * vacShift g m a c)))).mul hu

def cellPrice : ℝ := 4 * (Real.exp 1 * 2)

lemma cellPrice_pos : 2 ≤ cellPrice := by
  unfold cellPrice; linarith [Real.one_le_exp zero_le_one]

theorem cell_gap (ht : TraceBound 6 (by decide) {l}) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hh : 0 ≤ h) (hv : ∀ z ∈ lineDisk d, ‖z * vacShift g m a c‖ ≤ 1)
    (hs : ∀ z ∈ lineDisk d, ∀ φ : U,
      fieldJet h (cellFactor g (m + z * massShift g a c) c) φ ≤ ENNReal.ofReal 2) (φ : U) :
    fieldJet h (cellFactor g m a - cellFactor g m c) φ ≤ ENNReal.ofReal (cellPrice * d) := by
  have he : (cellFactor g m a - cellFactor g m c : U → ℂ) =
      cellPath g m a c 1 - cellPath g m a c 0 := by
    funext x; simp only [Pi.sub_apply,cellPath,one_mul,zero_mul,Complex.exp_zero,add_zero,adjust g m a c]
  rw [he]
  refine ((cellPath_entire ht g m a c).probe_jet d φ h).trans
    (probe_bound hd hd' (by positivity : 0 ≤ Real.exp 1 * 2) fun z hz => ?_)
  have hr := (ht.potential_regular MeasurableSet.univ g (m + z * massShift g a c) c).neg.exp
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (fieldJet_mul_le (Regular.const _) hr hh φ).trans
    (mul_le_mul ((fieldJet_const_le ..).trans (ENNReal.ofReal_le_ofReal ?_)) (hs z hz φ)
      zero_le zero_le)
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hv z hz))

def margin (O : Orbit P ε) :=
  P.A * O.S.gbar ^ (2-1/6:ℝ) - P.A * O.S.gbar ^ (2-1/64:ℝ)

lemma margin_pos (O : Orbit P ε) (he : P.A * ε < 1) : 0 < margin O :=
  sub_pos.mpr (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_gt O.S.pos (O.S.coupling_range.2.trans_lt he) (by norm_num))
    P.Ap)

lemma disk_small {f : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 0)) (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in atTop, ∀ z ∈ lineDisk d, ‖z * f k‖ ≤ r := by
  have he : 0 < d * (r/2) := by positivity
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hf).eventually_le_const he] with k hk z hz
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans ?_
  change ‖z‖ * d < 3/2 at hz
  rw [← mul_assoc]
  nlinarith

lemma disks (O : Orbit P ε) (he : P.A * ε < 1) {s t : ℕ → ℝ} (hst : Close s t)
    (hd : 0 < d) :
    ∀ᶠ k in atTop, (∀ z ∈ lineDisk d, ‖z * vacShift (O.x k).g (O.x k).m (s k) (t k)‖ ≤ 1) ∧
    ∀ z ∈ lineDisk d, InCouplingRange P.A O.S.gbar (1/6) (O.x k).g
      ((O.x k).m + z * massShift (O.x k).g (s k) (t k)) := by
  have hc : Close t t := by
    obtain ⟨K,hK,h⟩ := hst.1
    exact ⟨⟨K,hK,fun k => ⟨(h k).2,(h k).2⟩⟩,by simp⟩
  have hu := (g_close O).pair ((m_close O).pair (hst.pair hc))
  have hv := (hu.map (f := fun p => vacShift p.1 p.2.1 p.2.2.1 p.2.2.2)
    (by unfold vacShift; fun_prop)).diff
  have hm := (hu.map (f := fun p => massShift p.1 p.2.2.1 p.2.2.2)
    (by unfold massShift; fun_prop)).diff
  simp only [vacShift,massShift,sub_self,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sub_zero] at hv hm
  filter_upwards [disk_small hv hd one_pos,disk_small hm hd (margin_pos O he)] with k h₁ h₂
  refine ⟨h₁,fun z hz => ⟨(O.adm k).couplings.1,?_⟩⟩
  exact (norm_add_le_of_le (O.adm k).couplings.2 (h₂ z hz)).trans_eq (by change P.A * O.S.gbar ^ (2-1/64:ℝ) + margin O = _; unfold margin; ring)

lemma wick_close (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    Close (fun k => O.ck k) (fun _ => J.D.cov.C 0) := by
  refine Close.of_bound (B := N.K₁) (fun k => ?_) ?_
  · simp only [Real.norm_eq_abs]; exact ⟨O.ck_bound k,by rw [← hj.same]; exact J.cp_bound⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (Bulk.decay O (N.U*(1+N.W)))
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.norm_eq_abs]
  exact (hj.covariance hg hk.ne').nC _

lemma ct_close (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    Close (fun k => O.ct k) (fun _ => ctAt P.L ε J.D.cov) :=
  (cp_close hj hg).map (f := fun x => (P.L:ℝ)^(-(2 * scalingDimension ε)) * x) (by fun_prop)

end
end ConformalPhi4.Flow.FC.UV.Coupling
