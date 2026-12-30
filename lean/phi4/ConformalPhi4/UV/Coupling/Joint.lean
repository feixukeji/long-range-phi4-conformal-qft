import ConformalPhi4.UV.Coupling.Product
import ConformalPhi4.WardJointAverage

/-! 相容乘积的积分。分别组合两个端点的大场权，再用同一个 L² 估计。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

local notation "V" => Space X

lemma reg_one {κ : ℝ} (hk : 0 ≤ κ) (φ : V) : 1 ≤ largeReg κ φ :=
  Real.one_le_exp (mul_nonneg hk (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))

def envelope (O : Orbit P ε) (X : Finset Blk) (k : ℕ) (ζ : Sm) :=
  G P X ζ + G P X (linked O k ζ)

lemma env_pos (O : Orbit P ε) (X : Finset Blk) (k ζ) : 0 ≤ envelope O X k ζ :=
  add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

lemma combined (O : Orbit P ε) (k : ℕ) (ζ : Sm) (φ : V) :
    largeReg P.κ (cut X (linked O k ζ) + φ) * largeReg P.κ (cut X ζ + φ) ≤
      largeReg (4*P.κ) φ * envelope O X k ζ := by
  refine (mul_le_mul (largeReg_add_le P.κp.le _ _) (largeReg_add_le P.κp.le _ _)
    (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
  rw [mul_mul_mul_comm,mul_comm (largeReg _ _ * largeReg _ _)]
  apply mul_le_mul _ _ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
  · unfold largeReg; rw [← Real.exp_add]; exact le_of_eq (by congr 1; ring)
  have hn (x : V) : 0 ≤ gradientEnergy x :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp
  unfold envelope G largeReg
  rw [← Real.exp_add]
  rcases le_total (gradientEnergy (cut X ζ)) (gradientEnergy (cut X (linked O k ζ))) with hu|hu
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    nlinarith [hn (cut X ζ),P.κp]
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    nlinarith [hn (cut X (linked O k ζ)),P.κp]

theorem envelope_int (h : Higher O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hk : k ≠ 0) (hx : ∀ x ∈ X, x.lev = 0) (hn : X.card ≤ n) :
    Integrable (envelope O X k) J.M.P ∧ (∫ ζ, envelope O X k ζ ∂J.M.P) ≤ 2^n + 2^n := by
  have aux (I : O.S.rg.Shell) : Integrable (G P X) I.M.P ∧ (∫ ζ, G P X ζ ∂I.M.P) ≤ 2^n := by
    obtain ⟨hi,hb⟩ := h I X hx
    have hm : Measurable (G P X) := by
      unfold G
      simp_rw [largeReg_restrictSmooth]
      exact Finset.measurable_prod _ fun x _ => (measurable_const.mul
        (Finset.measurable_sum _ fun a _ => qI_meas x (pa_meas a))).exp
    have he (ζ) : G P X ζ ≤ (G P X ζ)^2 := by
      rw [sq]; exact le_mul_of_one_le_left (Real.exp_pos _).le
        (reg_one (mul_nonneg (by norm_num) P.κp.le) _)
    have hi' := hi.mono' hm.aestronglyMeasurable
      (ae_of_all _ fun ζ => (Real.norm_of_nonneg (show 0 ≤ G P X ζ from (Real.exp_pos _).le)).le.trans (he ζ))
    exact ⟨hi',(integral_mono hi' hi he).trans (hb.trans (pow_le_pow_right₀ one_le_two hn))⟩
  obtain ⟨ia,ha⟩ := aux J
  obtain ⟨ib,hb⟩ := aux (O.J k)
  have hm : Measurable (linked O k) := smooth_meas _ _
  have he : J.M.P.map (linked O k) = (O.J k).M.P := hj.coupled hg hk
  rw [← he] at ib hb
  rw [integral_map hm.aemeasurable ib.aestronglyMeasurable] at hb
  have ic := ib.comp_measurable hm
  exact ⟨ia.add ic,(integral_add ia ic).le.trans (add_le_add ha hb)⟩

local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

def MeasJets (μ : Measure Sm) (F : Sm → V → ℂ) :=
  ∀ j ≤ 9, ∀ x, AEStronglyMeasurable (fun ζ => iteratedFDeriv ℝ j (F ζ) x) μ

lemma measurable_eval {F : V → V → ℂ} (h : ContDiff ℝ 9 (Function.uncurry F))
    (μ : Measure Sm) {p : Sm → Sm} (hp : Measurable p) :
    MeasJets μ (fun ζ => F (cut X (p ζ))) := by
  let (l : Blk) : SecondCountableTopology (BlockL2 l) := Lp.SecondCountableTopology
  intro j hj x
  exact (continuous_right_jet h j hj x).comp_aestronglyMeasurable
    ((restrictSmooth_measurable 6 (by decide) X).comp hp).aestronglyMeasurable

lemma MeasJets.sub {μ : Measure Sm} {F H : Sm → V → ℂ}
    (hf : MeasJets μ F) (hg : MeasJets μ H)
    (rf : ∀ ζ, Regular (F ζ)) (rg : ∀ ζ, Regular (H ζ)) :
    MeasJets μ (fun ζ => F ζ - H ζ) := by
  intro j hj x
  have eq (ζ) : iteratedFDeriv ℝ j (F ζ - H ζ) x =
      iteratedFDeriv ℝ j (F ζ) x - iteratedFDeriv ℝ j (H ζ) x := by
    obtain ⟨A,ha⟩ := rf ζ
    obtain ⟨B,hb⟩ := rg ζ
    rw [← ha,← hb,iteratedFDeriv_sub_apply ((A.smooth.of_le (by exact_mod_cast hj)).contDiffAt)
      ((B.smooth.of_le (by exact_mod_cast hj)).contDiffAt)]
  simp_rw [eq]
  exact (hf j hj x).sub (hg j hj x)

lemma integrate_bound {μ : Measure Sm} {F : Sm → V → ℂ} {h κ : ℝ}
    (ht : TraceBound 6 (by decide) X) (hh : 0 < h) (hk : 0 ≤ κ)
    (hf : MeasJets μ F) (rf : ∀ ζ, Regular (F ζ))
    {b : Sm → ℝ} (hi : Integrable b μ) (hb : ∀ ζ, 0 ≤ b ζ)
    (hp : ∀ ζ φ, fieldJet h (F ζ) φ ≤ ENNReal.ofReal (largeReg κ φ * b ζ)) :
    (∀ φ, Integrable (fun ζ => F ζ φ) μ) ∧ Regular (fun φ => ∫ ζ, F ζ φ ∂μ) ∧
      ∀ φ, fieldJet h (fun y => ∫ ζ, F ζ y ∂μ) φ ≤
        ENNReal.ofReal (largeReg κ φ * ∫ ζ, b ζ ∂μ) := by
  choose K hK using rf
  have hd : SharpDom μ K := by
    apply SharpDom.of_jet hh
    · simp only [hK]; exact hf
    intro φ
    obtain ⟨c,hc,hs⟩ := largeReg_locally_bounded hk φ
    refine ⟨_,hs,_,hi.const_mul c,fun ζ => mul_nonneg hc (hb ζ),fun ζ y hy => ?_⟩
    rw [hK]
    exact (hp ζ y).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hy (hb ζ)))
  rw [show F = fun ζ => (K ζ).toFun from (funext hK).symm]
  refine ⟨hd.integrable,⟨hd.average ht,rfl⟩,fun φ => ?_⟩
  rw [← integral_const_mul]
  refine hd.average_jet_le ht h φ (hi.const_mul _) (fun ζ => mul_nonneg (Real.exp_pos _).le (hb ζ))
    (fun ζ => ?_)
  rw [hK]; exact hp ζ φ

def jointCost (n : ℕ) (b : ℝ) := b * (2^n + 2^n)

theorem joint_average (h : Higher O) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hk : k ≠ 0) (hx : ∀ x ∈ X, x.lev = 0) (hn : X.card ≤ n)
    {F H : V → V → ℂ} (hf : ContDiff ℝ 9 (Function.uncurry F))
    (hh : ContDiff ℝ 9 (Function.uncurry H)) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ht : ∀ ζ φ, JetPair O.S.rg.h (d + ∑ x ∈ X, charge O k x ζ)
      (b * (largeReg P.κ (cut X (linked O k ζ) + φ) * largeReg P.κ (cut X ζ + φ))) φ
      (F (cut X (linked O k ζ))) (H (cut X ζ))) (φ : V) :
    JetPair O.S.rg.h (d + defectBound O J n k) (jointCost n b * largeReg (4*P.κ) φ) φ
      (fun y => ∫ ζ, F (cut X ζ) y ∂(O.J k).M.P) (fun y => ∫ ζ, H (cut X ζ) y ∂J.M.P) := by
  let A := fun ζ => F (cut X (linked O k ζ))
  let B := fun ζ => H (cut X ζ)
  have hv := Bulk.trace O hx
  have hl : Measurable (linked O k) := smooth_meas _ _
  have hf' : MeasJets J.M.P A := measurable_eval hf _ hl
  have hh' : MeasJets J.M.P B := measurable_eval hh _ measurable_id
  obtain ⟨hi,hi'⟩ := envelope_int h hj hg hk hx hn
  obtain ⟨hw,hw'⟩ := weightedDefect_bound h hj hg hk hx hn
  have hp : 0 ≤ 4*P.κ := mul_nonneg (by norm_num) P.κp.le
  have hr (ζ) := (ht ζ 0).left
  have hs (ζ) := (ht ζ 0).right
  have hE (ζ y) := (ht ζ y).mono (add_nonneg hd (sum_nonneg fun _ _ => charge_pos ..))
    (show _ ≤ largeReg (4*P.κ) y * (b * envelope O X k ζ) from
      (mul_le_mul_of_nonneg_left (combined O k ζ y) hb).trans_eq (mul_left_comm ..))
  have hn' ζ := mul_nonneg hb (env_pos O X k ζ)
  obtain ⟨ia,ra,ba⟩ := integrate_bound hv O.hpos hp hf' hr (hi.const_mul b) hn' (fun ζ y => (hE ζ y).fst)
  obtain ⟨ib,rb,bb⟩ := integrate_bound hv O.hpos hp hh' hs (hi.const_mul b) hn' (fun ζ y => (hE ζ y).snd)
  have hD := integrate_bound hv O.hpos hp (hf'.sub hh' hr hs) (fun ζ => (hr ζ).sub (hs ζ))
    (((hi.mul_const d).add hw).const_mul b)
    (fun ζ => mul_nonneg hb (add_nonneg (mul_nonneg (env_pos ..) hd) (weightedDefect_pos ..)))
    (fun ζ y => (hE ζ y).gap.trans_eq (by
      dsimp only [Pi.add_apply,weightedDefect,envelope]; congr 1; ring))
  have he : (fun y => ∫ ζ, F (cut X ζ) y ∂(O.J k).M.P) = (fun y => ∫ ζ, A ζ y ∂J.M.P) := by
    funext y
    let (l : Blk) : SecondCountableTopology (BlockL2 l) := Lp.SecondCountableTopology
    have hm : AEStronglyMeasurable (fun ζ => F (cut X ζ) y) (J.M.P.map (linked O k)) :=
      (hf.continuous.comp (continuous_id.prodMk continuous_const)).comp_aestronglyMeasurable
        (restrictSmooth_measurable 6 (by decide) X).aestronglyMeasurable
    rw [← show J.M.P.map (linked O k) = (O.J k).M.P from hj.coupled hg hk,
      integral_map hl.aemeasurable hm]
  have hφ : 0 < largeReg (4*P.κ) φ := Real.exp_pos _
  have huv : largeReg (4*P.κ) φ * (∫ ζ, b * envelope O X k ζ ∂J.M.P) ≤
      jointCost n b * largeReg (4*P.κ) φ := by
    rw [integral_const_mul,mul_comm]; exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi' hb) hφ.le
  rw [he]
  refine ⟨by unfold jointCost; positivity,ra,rb,(ba φ).trans (ENNReal.ofReal_le_ofReal huv),
    (bb φ).trans (ENNReal.ofReal_le_ofReal huv),?_⟩
  rw [show (fun y => ∫ ζ, A ζ y ∂J.M.P) - (fun y => ∫ ζ, H (cut X ζ) y ∂J.M.P) =
    (fun y => ∫ ζ, (A ζ-B ζ) y ∂J.M.P) from funext fun y => (integral_sub (ia y) (ib y)).symm]
  refine (hD.2.2 φ).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (hi.mul_const d) hw,integral_mul_const,jointCost]
  have hu := (integral_nonneg (μ := J.M.P) (weightedDefect_pos O X k)).trans hw'
  have hz : (1:ℝ) ≤ 2^n + 2^n :=
    (one_le_pow₀ one_le_two).trans (le_add_of_nonneg_right (by positivity))
  have hw'' := hw'.trans (le_mul_of_one_le_left hu hz)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hi' hd) hw'') hb) hφ.le).trans_eq (by ring)

end
end ConformalPhi4.Flow.FC.UV.Coupling
