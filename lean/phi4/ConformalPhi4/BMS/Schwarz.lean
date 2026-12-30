import ConformalPhi4.BMS.AnalyticJet
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Schwarz 估计先对标量函数成立，再取有限个聚合物、基场和方向的
绝对和。每个测试的零阶消失性都可独立验证。 -/
open MeasureTheory Filter Topology Finset Asymptotics
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1000000

def Vanish (m : ℕ) (f : ℂ → ℂ) : Prop :=
  f =O[𝓝 0] (fun z : ℂ => z^(m+1))

namespace Vanish
variable {m : ℕ} {R B : ℝ} {f g : ℂ → ℂ}

lemma add (hf : Vanish m f) (hg : Vanish m g) :
    Vanish m (fun z => f z + g z) := IsBigO.add hf hg

lemma sub (hf : Vanish m f) (hg : Vanish m g) :
    Vanish m (fun z => f z - g z) := IsBigO.sub hf hg

lemma mul (hf : Vanish m f) (c : ℂ) : Vanish m (fun z => c * f z) :=
  IsBigO.const_mul_left hf c

lemma schwarz (hf : Vanish m f) (hd : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hb : ∀ z ∈ Metric.ball (0:ℂ) R, ‖f z‖ ≤ B) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) R) :
    ‖f z‖ ≤ B * (‖z‖ / R) ^ (m+1) := by
  have h₀ : f 0 = 0 := by
    obtain ⟨c,hc⟩ := (isBigO_iff.mp hf)
    have h := hc.self_of_nhds
    simpa using h
  have hsmall : (fun w => f w - f 0) =o[𝓝 (0:ℂ)] fun w => ‖w - 0‖^m := by
    simp only [h₀,sub_zero]
    simpa only [norm_pow] using (IsBigO.trans_isLittleO hf
      (isLittleO_pow_pow (Nat.lt_succ_self m))).norm_right
  have hm : Set.MapsTo f (Metric.ball 0 R) (Metric.closedBall (f 0) B) := by
    intro x hx
    simpa [Metric.mem_closedBall,h₀] using hb x hx
  simpa [h₀] using Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hm hsmall hz

lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} (hR : 0 < R)
    (hf : ∀ᶠ i in l, Vanish m (F i)) (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) (Metric.ball 0 R))
    (hb : ∀ᶠ i in l, ∀ z ∈ Metric.ball (0:ℂ) R, ‖F i z‖ ≤ B)
    (ht : ∀ z ∈ Metric.ball (0:ℂ) R, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    Vanish m f := by
  refine isBigO_iff.mpr ⟨B/R^(m+1),?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hR] with z hz
  rw [norm_pow,div_mul_eq_mul_div,mul_div_assoc,← div_pow]
  refine le_of_tendsto (ht z hz).norm ?_
  filter_upwards [hf,hd,hb] with i h h' h''
  exact h.schwarz h' h'' hz

private lemma rotate (c : ℂ) : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ u*c = (‖c‖:ℂ) := by
  by_cases h : c = 0
  · exact ⟨0,by simp,by simp [h]⟩
  refine ⟨(‖c‖:ℂ)/c,?_,div_mul_cancel₀ _ h⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]

def Tests (m : ℕ) (R : ℝ) (A : ℂ → ℝ≥0∞) :=
  {f : ℂ → ℂ // Vanish m f ∧ DifferentiableOn ℂ f (Metric.ball 0 R) ∧
    ∀ z ∈ Metric.ball (0:ℂ) R, ENNReal.ofReal ‖f z‖ ≤ A z}

def probe (m : ℕ) (R : ℝ) (A : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : Tests m R A, ENNReal.ofReal ‖t.val 1‖

variable {A D : ℂ → ℝ≥0∞}

instance : Nonempty (Tests m R A) :=
  ⟨⟨fun _ => 0,isBigO_zero _ _,differentiableOn_const _,by simp⟩⟩

lemma test (h : Vanish m f) (hd : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hb : ∀ z ∈ Metric.ball (0:ℂ) R, ENNReal.ofReal ‖f z‖ ≤ A z) :
    ENNReal.ofReal ‖f 1‖ ≤ probe m R A :=
  le_iSup (fun t : Tests m R A => ENNReal.ofReal ‖t.val 1‖) ⟨f,h,hd,hb⟩

lemma bound (hR : 1 < R) (hB : 0 ≤ B)
    (ha : ∀ z ∈ Metric.ball (0:ℂ) R, A z ≤ ENNReal.ofReal B) :
    probe m R A ≤ ENNReal.ofReal (B / R^(m+1)) := by
  refine iSup_le ?_
  rintro ⟨f,hf,hd,hb⟩
  apply ENNReal.ofReal_le_ofReal
  have ht := hf.schwarz hd (fun z hz => (ENNReal.ofReal_le_ofReal_iff hB).mp
    ((hb z hz).trans (ha z hz))) (z := 1) (by simpa using hR)
  simpa only [norm_one,one_mul,inv_pow,div_eq_mul_inv] using ht

lemma mono (he : ∀ z ∈ Metric.ball (0:ℂ) R, A z ≤ D z) :
    probe m R A ≤ probe m R D := by
  refine iSup_le ?_
  rintro ⟨f,hf,hd,hb⟩
  exact test hf hd fun z hz => (hb z hz).trans (he z hz)

lemma sum_two : probe m R A + probe m R D ≤ probe m R (fun z => A z + D z) := by
  unfold probe
  apply ENNReal.iSup_add_iSup_le
  rintro ⟨f,hf,hd,hb⟩ ⟨g,hg,hd',hb'⟩
  obtain ⟨u,hu,he⟩ := rotate (f 1)
  obtain ⟨v,hv,he'⟩ := rotate (g 1)
  have H : ∀ z ∈ Metric.ball (0:ℂ) R, ENNReal.ofReal ‖u*f z+v*g z‖ ≤ A z + D z := by
    intro z hz
    refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),norm_mul,norm_mul]
    exact add_le_add ((ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) hu)).trans
      (hb z hz)) ((ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) hv)).trans (hb' z hz))
  have ht := test ((hf.mul u).add (hg.mul v)) ((hd.const_mul _).add (hd'.const_mul _)) H
  rw [he,he',← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at ht
  exact ht

lemma scale (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    c * probe m R A ≤ probe m R (fun z => c * A z) := by
  have eq (x : ℂ) : ENNReal.ofReal ‖(c.toReal:ℂ)*x‖ = c * ENNReal.ofReal ‖x‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hc]
  unfold probe
  simp only [ENNReal.mul_iSup,iSup_le_iff]
  rintro ⟨f,hf,hd,hb⟩
  change c * ENNReal.ofReal ‖f 1‖ ≤ _
  rw [← eq]
  exact test (hf.mul _) (hd.const_mul _) fun z hz => by
    rw [eq]
    exact mul_le_mul_of_nonneg_left (hb z hz) zero_le

lemma sum {ι : Type*} (S : Finset ι) (a : ι → ℂ → ℝ≥0∞) :
    ∑ i ∈ S, probe m R (a i) ≤ probe m R (fun z => ∑ i ∈ S, a i z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (add_le_add le_rfl ih).trans sum_two

lemma polymer (L i : ℕ) (p : ℝ) {a : Finset Blk → ℝ≥0∞} {b : ℂ → Finset Blk → ℝ≥0∞}
    (h : ∀ X, IsPoly L i X → a X ≤ probe m R (fun z => b z X)) :
    polymerNorm L i p a ≤ probe m R (fun z => polymerNorm L i p (b z)) := by
  refine iSup_le fun y => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  refine (sum_le_sum fun X _ => (mul_le_mul_of_nonneg_left
    (h X.val X.property.1) (show 0 ≤ polymerWeight L p X.val from zero_le)).trans
      (scale _ ENNReal.ofReal_ne_top)).trans ?_
  refine (sum S (fun X z => polymerWeight L p X.val * b z X.val)).trans (mono fun z _ => ?_)
  exact (ENNReal.sum_le_tsum S).trans (le_iSup (fun x : {x : Blk // x.lev = i} =>
    ∑' X : {X : Finset Blk // IsPoly L i X ∧ x.val ∈ X},
      polymerWeight L p X.val * b z X.val) y)

end Vanish
end
end ConformalPhi4.BMS.Order
