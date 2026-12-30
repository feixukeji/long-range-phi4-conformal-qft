import ConformalPhi4.UV.Bulk.Sections
import ConformalPhi4.UV.Bulk.LocalR

/-! 单块上的 F_Q 积分及部分抽取对数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

variable {l : Blk} {b d a : ℝ}
local notation "U" => Space (singleton l)

def qBody (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (W : Finset Blk) (y : E3) (φ : U) :=
  let t : ℂ := blockValue φ y
  let c : ℂ := I.D.cov.Cp 0
  (gL O k)^2 * (36 * (sec O I 2 W y:ℂ) * (t^4-6*c*t^2+3*c^2) +
    48 * (sec O I 3 W y:ℂ) * (t^2-c) + 12 * (sec O I 4 W y:ℂ))

lemma qBody_eq (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (W : Finset Blk) :
    (fun φ : U => ∫ y in cb l, qBody O I k W y φ) =
      extractQ P.L (scalingDimension ε) I.D.cov (gL O k) W := by
  funext φ; rw [extractQ,← integral_const_mul]; rfl

lemma qBody_meas (O : Orbit P ε) (I : O.S.rg.Shell) (k : ℕ) (W : Finset Blk) (φ : U) :
    AEStronglyMeasurable (fun y => qBody O I k W y φ) (volume.restrict (cb l)) := by
  have hv : ContinuousOn (blockValue φ) (cb l) := ((fieldHasTraces φ).1 _ _).1.mono cb_sub_cube
  have ht := (Complex.continuous_ofReal.comp_continuousOn hv).aestronglyMeasurable (μ := volume) (cb_meas l)
  have hs (p) : AEStronglyMeasurable (fun y => (sec O I p W y:ℂ)) (volume.restrict (cb l)) :=
    (Complex.continuous_ofReal.measurable.comp (covarianceSection_measurable I.D p W)).aestronglyMeasurable
  unfold qBody
  refine aestronglyMeasurable_const.mul (((aestronglyMeasurable_const.mul (hs 2)).mul ?_).add
    ((aestronglyMeasurable_const.mul (hs 3)).mul ?_) |>.add (aestronglyMeasurable_const.mul (hs 4)))
  · exact ((ht.pow 4).sub (aestronglyMeasurable_const.mul (ht.pow 2))).add aestronglyMeasurable_const
  · exact (ht.pow 2).sub aestronglyMeasurable_const

def bodyCost (h b : ℝ) :=
  2*((2*b)^2 * (2*(2*(‖(36:ℂ)‖*b)*four h b) + 2*(2*(‖(48:ℂ)‖*b)*two h b) + 2*(‖(12:ℂ)‖*b)))

lemma bodyCost_nn (h : ℝ) (hb : 0 ≤ b) : 0 ≤ bodyCost h b := by
  have ht := two_nn h hb
  have hf := four_nn h hb
  unfold bodyCost; positivity

lemma qBody_deg (_hb : 0 ≤ b) (hd : 0 ≤ d) (H : Parameters O J k b d)
    (W : Finset Blk) {y} (hy : y ∈ cb l) (φ : U) :
    Deg O.S.rg.h d φ 4 (bodyCost O.S.rg.h b)
      (qBody O (O.J k) k W y) (qBody O J k W y) := by
  have hh : 1 ≤ O.S.rg.h := (by norm_num : (1:ℝ) ≤ 30).trans O.S.width
  have hc (p) (hp : p ∈ range 5) := (H.sectionBound p hp W y).deg O.hpos hd φ
  have ha (z : ℂ) := Deg.scalar O.hpos hd φ z
  obtain ⟨h₄,h₂⟩ := wick_pair (v := fun ψ : U => blockValue ψ y) H.cov
    (Deg.read (O.trace_one l) hh hd φ ⟨l,mem_singleton_self l⟩ (cb_sub_cube hy) (zeroIndex 2))
  simp only [wick4,wick2,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_ofNat] at h₄ h₂
  have h₁ := ((ha 36).mul (hc 2 (by decide))).mul h₄
  have h₃ := ((ha 48).mul (hc 3 (by decide))).mul h₂
  have h₅ := (ha 12).mul (hc 4 (by decide))
  exact ((H.quartic.deg O.hpos hd φ).pow 2).mul ((h₁.add h₃).add h₅)

lemma localQ_pair (hb : 0 ≤ b) (hd : 0 ≤ d) (H : Parameters O J k b d)
    (W : Finset Blk) (φ : U) :
    Deg O.S.rg.h d φ 4 (10*bodyCost O.S.rg.h b)
      (extractQ P.L (scalingDimension ε) (O.J k).D.cov (gL O k) W)
      (extractQ P.L (scalingDimension ε) J.D.cov (gL O k) W) := by
  have hr (I : O.S.rg.Shell) : Regular (fun ψ : U => ∫ y in cb l, qBody O I k W y ψ) := by
    rw [qBody_eq]
    exact (O.trace_one l).extractQ_regular I.D P.odd.pos _ _
  rw [← qBody_eq,← qBody_eq]
  exact Deg.integral O.hpos hd (bodyCost_nn _ hb) (qBody_meas _ _ _ _) (qBody_meas _ _ _ _)
    (hr _) (hr _) (fun y hy => qBody_deg hb hd H W hy) φ

def extractCost (O : Orbit P ε) (a b : ℝ) := 10*bodyCost O.S.rg.h b + rCost O a

lemma extractCost_nn (O : Orbit P ε) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ extractCost O a b :=
  add_nonneg (mul_nonneg (by norm_num) (bodyCost_nn _ hb)) (rCost_nn O ha)

def eachF (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (W : Finset Blk) (φ : U) :=
  stepF₀ P.L ε J.D.cov J.M.P (O.x k) W l + stepF₁ P.L ε J.D.cov J.M.P (O.x k) W l φ

lemma each_eq (O : Orbit P ε) (J : O.S.rg.Shell) (k : ℕ) (W : Finset Blk) :
    eachF (l := l) O J k W = fun φ =>
      extractQ P.L (scalingDimension ε) J.D.cov (gL O k) W φ +
        localExtractR P.L (scalingDimension ε) W (coef O J k) φ := by
  funext φ
  unfold eachF stepF₀ stepF₁ extractF₁
  rw [add_comm,sub_add_cancel]
  rfl

lemma each_pair (hb : 0 ≤ b) (hd : 0 ≤ d) (H : Parameters O J k b d)
    (ha : 1 ≤ a) (hc : CoefPairs O J k d a) {W : Finset Blk} (hw : W.card ≤ 8) (φ : U) :
    Deg O.S.rg.h d φ 4 (extractCost O a b) (eachF O (O.J k) k W) (eachF O J k W) := by
  rw [each_eq,each_eq]
  exact (localQ_pair hb hd H W φ).add (localR hd ha hc hw φ)

def logCost (O : Orbit P ε) (a b : ℝ) :=
  (↑(smCount 1):ℝ) * extractCost O a b + 10*potCost O.S.rg.h b

lemma log_pair (hb : 0 ≤ b) (hd : 0 ≤ d) (H : Parameters O J k b d)
    (ha : 1 ≤ a) (hc : CoefPairs O J k d a) {T : Sets} (ht : T ⊆ Flow.sm P.L l) (φ : U) :
    Deg O.S.rg.h d φ 4 (logCost O a b) (logPart O (O.J k) k T) (logPart O J k T) := by
  have hn : T.card ≤ smCount 1 :=
    (card_le_card ht).trans ((card_filter_le _ _).trans (sm_count _ (card_singleton l).le))
  have hs := Deg.sum O.hpos hd (extractCost_nn O (zero_le_one.trans ha) hb) T hn
    (F := eachF O (O.J k) k) (G := eachF O J k)
    (fun W hw => each_pair hb hd H ha hc (mem_SmA.mp (mem_filter.mp (ht hw)).1).2.2 φ)
  have hv := potential_pair (O.trace_one l) ((by norm_num : (1:ℝ) ≤ 30).trans O.S.width)
    hb hd H.quartic H.mass H.cov φ
  have he (I : O.S.rg.Shell) : logPart (l := l) O I k T =
      fun ψ => (∑ W ∈ T, eachF O I k W ψ) - coarse O I k ψ := by
    funext ψ; rw [logPart,sub_eq_add_neg,add_comm]; rfl
  rw [he,he]
  exact hs.sub hv

theorem log_comparison (ht : O.Ten) (h : Higher O) (h₂ : Second O) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) : LogComparison O J := by
  obtain ⟨a,_,ha⟩ := all_coefficients ht h h₂ hj hg
  obtain ⟨b,hb,hp⟩ := parameters hj hg
  refine ⟨max 1 (logCost O (max 1 a) b),le_max_left ..,fun d hd => ?_⟩
  filter_upwards [ha d hd,hp d hd] with k hk hK l _ T hT φ
  have hc : CoefPairs O J k d (max 1 a) := by
    intro X hx hn i
    obtain ⟨u,v,w⟩ := hk X hx hn i
    exact ⟨u.trans (le_max_right ..),v.trans (le_max_right ..),w⟩
  exact ((log_pair (zero_le_one.trans hb) hd.le hK (le_max_left ..) hc hT φ).mono (le_max_right ..)).jet

end
end ConformalPhi4.Flow.FC.UV.Bulk
