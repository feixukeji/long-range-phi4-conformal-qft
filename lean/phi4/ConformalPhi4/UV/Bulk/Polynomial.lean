import ConformalPhi4.UV.Bulk.Integral
import ConformalPhi4.UV.Bulk.Stability
import ConformalPhi4.UV.Coupling.AllRead

/-! 逐场的成对多项式界。幂次指场的增长阶，与导数阶数独立。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

variable {X : Finset Blk} {h d a b : ℝ} {n m : ℕ} {φ : Space X}
  {f g u v : Space X → ℂ}

structure Deg (h d : ℝ) (φ : Space X) (n : ℕ) (a : ℝ) (f g : Space X → ℂ) : Prop where
  hh : 0 < h
  hd : 0 ≤ d
  pos : 0 ≤ a
  jet : JetPair h d (a * size φ ^ n) φ f g

namespace Deg

lemma raise (H : Deg h d φ n a f g) (hm : n ≤ m) :
    Deg h d φ m a f g :=
  ⟨H.hh,H.hd,H.pos,H.jet.mono H.hd
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_one φ) hm) H.pos)⟩

lemma mono (H : Deg h d φ n a f g) (hb : a ≤ b) :
    Deg h d φ n b f g :=
  ⟨H.hh,H.hd,H.pos.trans hb,H.jet.mono H.hd
    (mul_le_mul_of_nonneg_right hb (pow_nonneg (size_pos _).le _))⟩

lemma add (F : Deg h d φ n a f g) (G : Deg h d φ m b u v) :
    Deg h d φ (max n m) (a+b) (fun x => f x+u x) (fun x => g x+v x) := by
  refine ⟨F.hh,F.hd,add_nonneg F.pos G.pos,?_⟩
  rw [add_mul]
  exact (F.raise (le_max_left ..)).jet.add (G.raise (le_max_right ..)).jet F.hd

lemma sub (F : Deg h d φ n a f g) (G : Deg h d φ m b u v) :
    Deg h d φ (max n m) (a+b) (fun x => f x-u x) (fun x => g x-v x) := by
  refine ⟨F.hh,F.hd,add_nonneg F.pos G.pos,?_⟩
  rw [add_mul]
  exact (F.raise (le_max_left ..)).jet.sub (G.raise (le_max_right ..)).jet F.hd

lemma mul (F : Deg h d φ n a f g) (G : Deg h d φ m b u v) :
    Deg h d φ (n+m) (2*(a*b)) (fun x => f x*u x) (fun x => g x*v x) := by
  refine ⟨F.hh,F.hd,mul_nonneg zero_le_two (mul_nonneg F.pos G.pos),?_⟩
  rw [pow_add,mul_assoc (2:ℝ),mul_mul_mul_comm a b]
  exact F.jet.mul G.jet F.hh.le F.hd

lemma scalar (hh : 0 < h) (hd : 0 ≤ d) (φ : Space X) (z : ℂ) :
    Deg h d φ 0 ‖z‖ (fun _ => z) (fun _ => z) :=
  ⟨hh,hd,norm_nonneg _,by rw [pow_zero,mul_one]; exact JetPair.const ..⟩

lemma param (hh : 0 < h) (hd : 0 ≤ d) (φ : Space X) {z w : ℂ}
    (hz : ‖z‖ ≤ a) (hw : ‖w‖ ≤ a) (he : ‖z-w‖ ≤ a*d) :
    Deg h d φ 0 a (fun _ => z) (fun _ => w) := by
  have ha := (norm_nonneg _).trans hz
  refine ⟨hh,hd,ha,?_⟩
  rw [pow_zero,mul_one]
  exact ⟨ha,.const _,.const _,(fieldJet_const_le ..).trans (ENNReal.ofReal_le_ofReal hz),
    (fieldJet_const_le ..).trans (ENNReal.ofReal_le_ofReal hw),
    (fieldJet_const_le φ h (z-w)).trans (ENNReal.ofReal_le_ofReal he)⟩

lemma real (hh : 0 < h) (hd : 0 ≤ d) (φ : Space X) {z w : ℝ}
    (hz : |z| ≤ a) (hw : |w| ≤ a) (he : |z-w| ≤ a*d) :
    Deg h d φ 0 a (fun _ => (z:ℂ)) (fun _ => (w:ℂ)) := by
  apply param hh hd
  · simpa using hz
  · simpa using hw
  · rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

lemma pow (F : Deg h d φ n a f g) (m : ℕ) :
    Deg h d φ (n*m) ((2*a)^m) (fun x => f x^m) (fun x => g x^m) := by
  induction m with
  | zero => simpa using scalar F.hh F.hd φ 1
  | succ m ih =>
    simp only [Nat.mul_succ,pow_succ]
    rw [show (2*a)^m * (2*a) = 2*((2*a)^m*a) by ring]
    exact ih.mul F

lemma sum {ι : Type} {F G : ι → Space X → ℂ} (hh : 0 < h) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (S : Finset ι) (hm : S.card ≤ m)
    (H : ∀ i ∈ S, Deg h d φ n a (F i) (G i)) :
    Deg h d φ n (m*a) (fun x => ∑ i ∈ S, F i x) (fun x => ∑ i ∈ S, G i x) := by
  refine ⟨hh,hd,by positivity,?_⟩
  rw [mul_assoc]
  exact JetPair.sum_const S hm (mul_nonneg ha (pow_nonneg (size_pos _).le _)) hd
    (fun i hi => (H i hi).jet)

lemma read (B : TraceBound 6 (by decide) X) (hh : 1 ≤ h) (hd : 0 ≤ d) (φ : Space X)
    (x : X) {z : E3} (hz : z ∈ cube x.val.pos) (i : Spatial.Low) :
    Deg h d φ 1 h (fun y => (fieldTrace y x i z:ℂ)) (fun y => (fieldTrace y x i z:ℂ)) := by
  have hp := zero_lt_one.trans_le hh
  have hr := Projection.read_bound x hz B hp φ i
  have he : fieldJet h (Projection.read x hz i) φ ≤ ENNReal.ofReal (h * size φ ^ 1) := by
    refine hr.2.trans ?_
    rw [Projection.size,← ENNReal.ofReal_mul' hp.le,pow_one,size]
    apply ENNReal.ofReal_le_ofReal
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul]
    nlinarith [apply_nonneg (directionNorm 6 (show 2 ≤ 6 by decide) X) φ]
  refine ⟨hp,hd,hp.le,⟨mul_nonneg hp.le (pow_nonneg (size_pos _).le _),hr.1,hr.1,he,he,?_⟩⟩
  rw [sub_self]; exact (fieldJet_const_le φ h 0).trans (by simp)

lemma integral {l : Blk} {F G : E3 → Space X → ℂ}
    (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hf : ∀ x, AEStronglyMeasurable (fun z => F z x) (volume.restrict (cb l)))
    (hg : ∀ x, AEStronglyMeasurable (fun z => G z x) (volume.restrict (cb l)))
    (rf : Regular (fun x => ∫ z in cb l, F z x)) (rg : Regular (fun x => ∫ z in cb l, G z x))
    (H : ∀ z ∈ cb l, ∀ x, Deg h d x n a (F z) (G z)) (φ : Space X) :
    Deg h d φ n (10*a) (fun x => ∫ z in cb l, F z x) (fun x => ∫ z in cb l, G z x) := by
  have hc := Mixed.average_pair (n := n) hh hd (integrable_const a) hf hg rf rg
    ((ae_restrict_mem (cb_meas l)).mono fun z hz x => (H z hz x).jet) φ
  simp only [integral_const,Measure.real,Measure.restrict_apply_univ,cb_vol,
    ENNReal.toReal_one,one_smul] at hc
  exact ⟨hh,hd,by positivity,hc⟩

end Deg

end
end ConformalPhi4.Flow.FC.UV.Bulk

