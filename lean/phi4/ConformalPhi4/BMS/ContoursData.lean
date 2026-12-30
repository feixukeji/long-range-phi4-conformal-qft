import ConformalPhi4.BMS.ContoursQuadratic
import ConformalPhi4.BMS.Regularity

/-! 轮廓同时用到的局部估计。小量 d 的上界独立于 ε 的下界。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling GaussianSquare Classical
open private PEstimate.polynomial_regulator from ConformalPhi4.BMS.PBound
open private PotentialEstimate.scale PotentialEstimate.scale_one from ConformalPhi4.BMS.Potential
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
  {K₁ K₀ Kᵥ Cₗ G A κ κ' c cmin ε d δ η B s h r α : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}

theorem local_box (n σ : ℕ) (hs : 4 ≤ σ) (h₁ : 0 < K₁) (ha : 0 < A)
    (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ) (hb : 10*κ ≤ GaussianSquare.budget K₁ σ) :
    ∃ cmax > 0, ∀ cmin > 0, ∀ L : ℕ, 1 ≤ L →
    ∃ K₀ > 0, ∃ Kᵥ Cₗ G : ℝ, ∃ d₀ > 0, ∀ {hσ : 2 ≤ σ} {ε d c : ℝ},
      c ∈ Set.Icc cmin cmax → ε ∈ Set.Ioc (0:ℝ) (1/5) → (L:ℝ)^ε ≤ 2 →
      d ∈ Set.Ioc (0:ℝ) d₀ → ∀ C ≥ Cₗ, ∀ (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D),
      LocalEstimates n K₁ K₀ Kᵥ C A κ κ' c (1/8) G σ L hσ ε d 4 D M := by
  obtain ⟨V,_,hv⟩ := local_explicit n K₁ h₁
  obtain ⟨cmax,hcmax,h⟩ := hv σ hs A ha κ κ' hk (by linarith) hk'
  refine ⟨cmax,hcmax,?_⟩
  intro cmin hmin L hL
  obtain ⟨K,hK,G,_,hu⟩ := h cmin hmin
  obtain ⟨C₀,_,d₀,hd₀,H⟩ := hu 4 L hL
  obtain ⟨s,hsp,hs'⟩ := readout_threshold n L cmin A
  refine ⟨K,hK,V,C₀,G (1/8),min s d₀,lt_min hsp hd₀,?_⟩
  intro hσ ε d c hc he hLe hd C hC D M
  obtain ⟨hds',hδ⟩ := le_min_iff.mp hd.2
  obtain ⟨hd₁,_,_,hm⟩ := hs' d ⟨hd.1,hds'⟩
  exact H ε ⟨he.1,by linarith [he.2]⟩ hLe d ⟨hd.1,hd₁⟩ hδ hm c hc D M
    (1/8) (by norm_num) K le_rfl C hC

def control (K A : ℝ) := max 1 (max K A)
lemma big (K A : ℝ) : 1 ≤ control K A := le_max_left ..
lemma geK (K A : ℝ) : K ≤ control K A := (le_max_left ..).trans (le_max_right ..)
lemma geA (K A : ℝ) : A ≤ control K A := (le_max_right ..).trans (le_max_right ..)

def tilt (star : Bool) : ℝ := if star then 11/12 else 1/4
def slope (star : Bool) (d : ℝ) := if star then 1 else d^(1/4:ℝ)
def width (star : Bool) (L : ℕ) (ε c d : ℝ) :=
  if star then referenceRadius L ε else activityRadius c d

structure Setup (n σ L : ℕ) (hσ : 2 ≤ σ) (K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η : ℝ)
    (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D) (u : StepInput σ hσ) : Prop where
  hn : 9 ≤ n
  hs : 4 ≤ σ
  ho : Odd L
  hl : 180 ≤ L
  h₁ : 0 < K₁
  h₀ : 0 < K₀
  ha : 0 < A
  hk : 0 < κ
  hk' : κ' ∈ Set.Ioc 0 κ
  hb : 10*κ ≤ GaussianSquare.budget K₁ σ
  hc : 0 < c
  he : ε ∈ Set.Ioc (0:ℝ) (1/5)
  he' : (L:ℝ)^ε ≤ 2
  hd : d ∈ Set.Ioc (0:ℝ) 1
  hη : η ∈ Set.Icc (0:ℝ) (3/16)
  hδ : δ ≤ 1/6
  hmu : (L:ℝ)^2*(A*d^(2-1/6:ℝ)) ≤ d
  hh : c ≤ Stability.cap n (control K₁ A)
  hsmall : d*(L:ℝ)^4 ≤ Stability.cap n (control K₁ A)^4
  hr : (referenceRadius L ε / activityRadius c d)^n ≤ d^2
  est : LocalEstimates n K₁ K₀ Kᵥ Cₗ A κ κ' c (1/8) G σ L hσ ε d 4 D M
  input : InStepRange n L A A κ c ε d δ η u

namespace Setup
variable (H : Setup n σ L hσ K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η D M u)
include H

lemma L1 : 1 ≤ (L:ℝ) := by exact_mod_cast H.ho.pos
lemma ep : ε ∈ Set.Ioc (0:ℝ) 1 := ⟨H.he.1,by linarith [H.he.2]⟩
lemma coup : InCouplingRange A d (1/6) u.g u.m :=
  coupling_widen H.ha H.hd H.hδ H.input.couplings
lemma αp : 0 < fluctuationStrength L ε κ' :=
  mul_pos H.hk'.1 (Real.rpow_pos_of_pos (zero_lt_one.trans_le H.L1) _)
lemma hp : 0 < activityRadius c d := mul_pos H.hc (Real.rpow_pos_of_pos H.hd.1 _)
lemma tp : 0 < referenceRadius L ε := (reference_bounds H.ho.pos H.ep).1

lemma couples : Couplings (control K₁ A) A d (D.cov.C 0) (ctAt L ε D.cov) u.g u.m := by
  obtain ⟨hr,hg,hm,_⟩ := local_couplings H.ho.pos H.ep H.he' H.hd.1 H.hmu H.coup
  obtain ⟨h₁,h₂,_⟩ := local_variances H.ho.pos H.ep D (geK K₁ A)
  exact ⟨hr,hg,hm,H.coup.2,h₁,by rw [ctAt,StepReg.scale_two]; exact h₂⟩

lemma widths (star : Bool) :
    Width n (control K₁ A) d (slope star d) (width star L ε c d) (d ^ tilt star) ∧
    slope star d * width star L ε c d ≤ L := by
  have hB := big K₁ A
  have hd := H.hd.1
  have hd' := H.hd.2
  have hl := H.L1
  have h₀ := (le_mul_of_one_le_right hd.le (one_le_pow₀ hl)).trans H.hsmall
  have hc := H.hc
  have hhh : d*(activityRadius c d)^4 ≤ Stability.cap n (control K₁ A)^4 := by
    rw [radius_fourth hd]
    exact pow_le_pow_left₀ hc.le H.hh _
  have ht' := (reference_bounds H.ho.pos H.ep).2
  have hsmall := H.hsmall
  unfold Stability.cap at h₀ hhh hsmall
  rw [max_eq_right hB] at h₀ hhh hsmall
  cases star
  · simp only [slope,width,tilt,Bool.false_eq_true,if_false]
    refine ⟨⟨hB,hd,h₀,H.hp,hhh,by positivity, Real.rpow_le_one hd.le hd' (by norm_num),
      by positivity,?_,?_⟩,?_⟩
    · rw [div_le_iff₀ (by positivity),← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd]
      norm_num
    · rw [div_le_iff₀ (by positivity),← Real.rpow_mul_natCast hd.le,
        ← Real.rpow_mul_natCast hd.le,← Real.rpow_add hd]
      exact Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num)
    · rw [activityRadius,mul_left_comm,← Real.rpow_add hd,add_neg_cancel,Real.rpow_zero,mul_one]
      exact H.hh.trans ((Stability.cap_bounds ..).2.trans hl)
  · simp only [slope,width,tilt,if_true,one_mul]
    refine ⟨⟨hB,hd,h₀,H.tp, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.tp.le ht' _) hd.le).trans
      hsmall,one_pos,le_rfl,by positivity,?_,?_⟩,ht'⟩
    · rw [one_pow,div_one]
      exact (Real.rpow_one d).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num))
    · rw [← Real.rpow_mul_natCast hd.le]; norm_num

end Setup

def RegCost (σ L : ℕ) (κ κ' J : ℝ) :=
  ∀ {hσ : 2 ≤ σ} {X : Finset Blk} {ε : ℝ}, ε ∈ Set.Ioc (0:ℝ) 1 →
    ∀ ζ : Field σ hσ X, ((L:ℝ)+directionNorm σ hσ X ζ)^15 ≤
      J * fluctReg κ (fluctuationStrength L ε κ') ζ

lemma regCost_exists (hs : 4 ≤ σ) (hl : 1 ≤ L) (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ) :
    ∃ J : ℝ, 0 < J ∧ RegCost σ L κ κ' J := by
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast hl
  have hl' := zero_lt_one.trans_le hL
  have hk'p := hk'.1
  obtain ⟨J,hJ,h⟩ := PEstimate.polynomial_regulator σ hs (by positivity : 0 < κ/3)
    (by positivity : 0 < κ'*(L:ℝ)^(-2:ℝ)/3) hL
  refine ⟨J^3,by positivity,?_⟩
  intro hσ X ε he ζ
  let α := fluctuationStrength L ε κ'
  have hα : κ'*(L:ℝ)^(-2:ℝ)/3 ≤ α/3 :=
    div_le_div_of_nonneg_right (fluctuation_strength_bounds hl he hk').1 (by norm_num)
  have ht := h hα ζ
  have hn := apply_nonneg (directionNorm σ hσ X) ζ
  refine le_trans (le_of_eq (pow_mul _ 5 3)) ((pow_le_pow_left₀ (by positivity) ht 3).trans_eq ?_)
  rw [mul_pow]
  congr 1
  rw [fluctReg,fluctReg,largeReg,largeReg,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  unfold α
  ring

variable {K J : ℝ}

structure Costs (σ L : ℕ) (κ κ' K J : ℝ) : Prop where
  kp : 0 < K
  jp : 0 < J
  sixth : ∀ {hσ : 2 ≤ σ}, Sixth σ hσ K κ
  reg : RegCost σ L κ κ' J

lemma costs_exists (hs : 4 ≤ σ) (hl : 1 ≤ L) (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ) :
    ∃ K J, Costs σ L κ κ' K J := by
  obtain ⟨K,hK,h⟩ := sixth_exists hs hk
  obtain ⟨J,hJ,h'⟩ := regCost_exists hs hl hk hk'
  exact ⟨K,J,hK,hJ,fun {_} => h,h'⟩

lemma size_le (star : Bool) {F : Field σ hσ X → Field σ hσ X → ℂ}
    (H : ∀ ζ φ, fieldJet n h (F ζ) (Fluct.evalAt star φ) ≤
      ENNReal.ofReal (B * Fluct.reg star κ α ζ φ)) :
    Fluct.size star n h κ α F ≤ ENNReal.ofReal B := by
  have he (ζ φ) := (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr
    (Fluct.reg_pos star κ α ζ φ)).ne' ENNReal.ofReal_ne_top).mpr
    ((H ζ φ).trans_eq (ENNReal.ofReal_mul' (Fluct.reg_pos star κ α ζ φ).le))
  cases star
  · exact iSup_le fun ζ => iSup_le (he ζ)
  · exact iSup_le fun ζ => he ζ 0

lemma reg_le (hk : 0 < κ) (α : ℝ) (star : Bool) (ζ φ ξ : Field σ hσ X)
    (he : ξ = ζ+Fluct.evalAt star φ ∨ ξ = Fluct.evalAt star φ)
    (hz : star = true → ξ = 0) :
    fluctReg κ α ζ * largeReg κ ξ ≤ Fluct.reg star κ α ζ φ := by
  have hf : 0 ≤ fluctReg κ α ζ := by unfold fluctReg largeReg; positivity
  cases star
  · change _ ≤ largeReg κ (ζ+φ) * largeReg κ φ * fluctReg κ α ζ
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hf
    rcases he with rfl|rfl
    · exact le_mul_of_one_le_right (Real.exp_pos _).le (large_one hk _)
    · exact le_mul_of_one_le_left (Real.exp_pos _).le (large_one hk _)
  · rw [hz rfl,show largeReg κ (0 : Field σ hσ X) = 1 by simp [largeReg,gradientEnergy],mul_one]
    exact le_rfl

def pPrice (n : ℕ) (K₁ A J : ℝ) := pFee n (control K₁ A) A * J
def qPrice (n L : ℕ) (K₁ A K J : ℝ) :=
  QEstimate.total L 0 (activityFee n (control K₁ A) K * J)

namespace Setup
variable (H : Setup n σ L hσ K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η D M u)
    (T : Costs σ L κ κ' K J)
    {z : ℂ} {star : Bool}
local notation "w" => width star L ε c d
local notation "α₀" => fluctuationStrength L ε κ'
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X
include H

lemma slope_or (star : Bool) (φ : V) : slope star d ^ 4 = d ∨ Fluct.evalAt star φ = 0 := by
  cases star
  · left; simp only [slope, Bool.false_eq_true, if_false, ← Real.rpow_mul_natCast H.hd.1.le]
    norm_num
  · exact Or.inr rfl

lemma select (star : Bool) (ζ φ : V) : ∃ ξ,
    (ξ = ζ+Fluct.evalAt star φ ∨ ξ = Fluct.evalAt star φ) ∧
    slope star d ^ 4 * quart ξ ≤ d * quart (ζ+Fluct.evalAt star φ) ∧
    slope star d ^ 4 * quart ξ ≤ d * quart (Fluct.evalAt star φ) ∧
    (star = true → ξ = 0) := by
  cases star
  · obtain ⟨ξ,h₁,h₂,h₃,_⟩ := choose_end ζ _ H.hd.1 (H.slope_or false φ)
    exact ⟨ξ,h₁,h₂,h₃,by simp⟩
  · change ∃ ξ, (ξ = ζ+0 ∨ ξ = 0) ∧ _ ∧ _ ∧ _
    refine ⟨0,Or.inr rfl,?_,?_,fun _ => rfl⟩
    · rw [quart_zero,mul_zero]
      exact mul_nonneg H.hd.1.le (quart_nn _)
    · simp [Fluct.evalAt,quart_zero]

include T

lemma single_bound (hr : 0 < r) (hz : ‖z‖ * d ^ tilt star ≤ r) (l : Blk) :
    Fluct.size star n w κ α₀ (single (hσ := hσ) (l := l) u.g u.m (D.cov.C 0)
      (ctAt L ε D.cov) z) ≤ ENNReal.ofReal (pPrice n K₁ A J * powers r) := by
  apply size_le
  intro ζ φ
  let Z := (L:ℝ) + directionNorm σ hσ {l} ζ
  have hz₀ := apply_nonneg (directionNorm σ hσ {l}) ζ
  have hl : (L:ℝ) ≤ Z := le_add_of_nonneg_right hz₀
  have hw := H.widths star
  have hh := single_point (by have := H.hn; omega : 1 ≤ n) H.hs hw.1 H.ha H.couples
    ζ _ (H.L1.trans hl) (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hw.2.trans hl)
    (H.slope_or star φ) hr hz
  have hle := T.reg H.ep ζ
  have hj : fluctReg κ α₀ ζ ≤ Fluct.reg star κ α₀ ζ φ := by
    cases star
    · exact le_mul_of_one_le_left (by unfold fluctReg largeReg; positivity)
        (one_le_mul_of_one_le_of_one_le (large_one H.hk _) (large_one H.hk _))
    · exact le_rfl
  refine hh.jet.trans (ENNReal.ofReal_le_ofReal ?_)
  have := pFee_pos n (big K₁ A) H.ha
  have := powers_pos hr
  refine (mul_le_mul_of_nonneg_left
    (hle.trans (mul_le_mul_of_nonneg_left hj T.jp.le)) (by positivity)).trans_eq ?_
  unfold pPrice; ring

lemma quad_bound (hr : 0 < r) (hz : ‖z‖ * d ^ tilt star ≤ r) :
    polymerNorm L 0 0 (fun X => Fluct.size star n w κ α₀
      (quadratic (hσ := hσ) (X := X) L u.g u.m D.C u.w (D.cov.C 0) (ctAt L ε D.cov) z)) ≤
        ENNReal.ofReal (qPrice n L K₁ A K J * powers r) := by
  have hp := activityFee_pos n (big K₁ A) T.kp
  have hpw := powers_pos hr
  refine QEstimate.global_le H.ho.pos 0 0 _ (mul_pos hp T.jp) hpw ?_ ?_
  · intro Y hY h2
    apply size_le
    intro ζ φ
    obtain ⟨ξ,hξ,h₁,h₂,h₀⟩ := H.select star ζ φ
    let Z := (L:ℝ) + directionNorm σ hσ Y ζ
    have hl : (L:ℝ) ≤ Z := le_add_of_nonneg_right (apply_nonneg _ _)
    have hw := H.widths star
    have he := activity_point H.hs hw.1 H.couples H.ho.pos hY h2 T.kp T.sixth
      (H.input.kernels.trans (geA ..)) (D := D.C)
      (fun a ha y hy => (D.shortDistance a ha y hy).1.trans (geK ..)) D.reflection_C ζ _ ξ
      (H.L1.trans hl) (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hw.2.trans hl)
      hξ h₁ h₂ hr hz
    have hreg := reg_le H.hk α₀ star ζ φ ξ hξ h₀
    have hg : 0 ≤ largeReg κ ξ := (Real.exp_pos _).le
    have hl' := T.reg H.ep ζ
    refine he.jet.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc (_ * powers r)]
    have hu := (mul_le_mul_of_nonneg_right hl' hg).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hreg T.jp.le))
    exact (mul_le_mul_of_nonneg_left hu (mul_pos hp hpw).le).trans_eq (by ring)
  · intro Y hY
    have he : quadratic (hσ := hσ) (X := Y) L u.g u.m D.C u.w (D.cov.C 0)
        (ctAt L ε D.cov) z = fun _ _ => 0 := by
      funext ζ ψ; simp [quadratic,localQ,tX_empty hY]
    rw [he]
    cases star <;> simp [Fluct.size,fluctNorm,jointNorm,zeroFieldNorm,QEstimate.jet_zero]

end Setup

end
end ConformalPhi4.BMS.Order.Interpolation
