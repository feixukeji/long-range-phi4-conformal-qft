import ConformalPhi4.BMS.ContoursSize
import ConformalPhi4.BMS.EntirePath

/-! 辅助复参数路径的可积输入与混合喷射整性。 -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling StepReg Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {l : Blk}
  {K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η h r α K J : ℝ}
  {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}
local notation "V" => Field σ hσ X

lemma single_reg (hs : 4 ≤ σ) (z g m : ℂ) (b b' : ℝ) (ζ : Field σ hσ {l}) :
    Reg n (single g m b b' z ζ) := by
  have hv (g m : ℂ) (b : ℝ) :=
    potential_reg n (trace_bound_uniform (X := {l}) (hσ := hσ) hs) g m b
  have hf (g m) : Reg n (diffV g m b b' ζ) := ((hv g m b).shift ζ).sub (hv g m b')
  have he := (hv g m b').neg.exp
  have h₁ := he.mul (hf g 0).neg
  have h₂ := he.mul ((((hf g 0).mul (hf g 0)).mul (Reg.const (2:ℂ)⁻¹)).sub (hf 0 m))
  have hp := ((hv g m b).neg.exp.shift ζ).sub he
  unfold single
  simp only [div_eq_mul_inv,sq]
  exact (((Reg.const _).mul h₁).add ((Reg.const _).mul h₂)).add
    ((Reg.const _).mul ((hp.sub h₁).sub h₂))

lemma single_meas (hs : 4 ≤ σ) (z g m : ℂ) (b b' : ℝ) (φ : Field σ hσ {l}) :
    Measurable (fun ζ : Sm => single g m b b' z (restrictSmooth σ hσ {l} ζ) φ) := by
  have hv (g m : ℂ) (b : ℝ) := read_meas (potential_reg 1 (trace_bound_uniform hs) g m b) φ
  unfold single localP diffV
  dsimp only
  fun_prop

structure Lift (n L : ℕ) (ε : ℝ) (D : Cov) (u : StepInput σ hσ) (z : ℂ)
    (U : ∀ X, DoubleActivity n σ hσ X) (P : ∀ l : Blk, DoubleActivity n σ hσ {l}) : Prop where
  left : ∀ X ζ, (U X ζ).toFun = activity L ε D u z X ζ
  right : ∀ l ζ, (P l ζ).toFun = oneP L ε D u z l ζ

variable {U : ∀ X, DoubleActivity n σ hσ X} {P : ∀ l : Blk, DoubleActivity n σ hσ {l}} {z : ℂ}

lemma Lift.data (H : Lift n L ε D.cov u z U P) : Fluct.data U P = factors L ε D.cov u z := by
  funext i
  cases i with
  | inl X => exact funext (H.left X)
  | inr l => exact funext (H.right l)

lemma Lift.total (H : Lift n L ε D.cov u z U P) (star : Bool) (h κ α : ℝ) :
    Fluct.total star L h κ α U P = inputSum star n L ε h κ α D.cov u z := by
  unfold Fluct.total Fluct.kSize Fluct.pSize inputSum
  simp only [H.left,H.right]

namespace Setup
variable (H : Setup n σ L hσ K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η D M u)
    (T : Costs σ L κ κ' K J)
local notation "h₀" => activityRadius c d
local notation "α₀" => fluctuationStrength L ε κ'
include H

lemma bare : Setup n σ L hσ K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ 0 D M (bareR u) := by
  refine { H with hη := ⟨le_rfl,by norm_num⟩, input := ?_ }
  refine ⟨H.input.couplings,H.input.kernels,⟨?_,?_,?_⟩,fun _ _ _ => rfl,
    fun _ _ => Reg.const 0,?_,?_⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · simp [globalFieldNorm,polymerNorm,bareR,fieldNorm,QEstimate.jet_zero]
  · simp [globalZeroNorm,polymerNorm,bareR,zeroFieldNorm,QEstimate.jet_zero]

lemma supported (z : ℂ) (X) (hn : ¬ IsPoly L 0 X) (ζ φ : Field σ hσ X) :
    activity L ε D.cov u z X ζ φ = 0 := by
  simp [activity,stepInputK,localQ,hn,H.input.support X hn]

lemma act_reg (z : ℂ) (X) (ζ : Field σ hσ X) : Reg n (activity L ε D.cov u z X ζ) := by
  rw [activity_eq D]
  exact (H.quad_reg z X ζ).add ((Reg.const _).mul ((H.Rreg X).shift ζ))

lemma act_meas (z : ℂ) (X) (φ : Field σ hσ X) :
    Measurable (fun ζ : Sm => activity L ε D.cov u z X (restrictSmooth σ hσ X ζ) φ) := by
  have hi := read_meas (input_reg H.hs H.ho D H.input X) φ
  have hq := read_meas (H.Qreg X) φ
  unfold activity
  dsimp only
  fun_prop

lemma dom (Y : Finset Blk) (hy : ∀ y ∈ Y, y.lev = 0) :
    Integrable (fun ζ => fluctReg (3*κ) α₀ (restrictSmooth σ hσ Y ζ)) M.P := by
  have hk := H.hk
  exact (regulator_bound (hσ := hσ) H.h₁ (by positivity : 0 < 3*κ) (by linarith [H.hb])
    ⟨H.hk'.1,by linarith [H.hk'.2]⟩ H.ho.pos H.he.1 M hy 0).2.1

lemma nonneg_dim : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [H.he.2]

include T

lemma build (z : ℂ) : ∃ U : ∀ X, DoubleActivity n σ hσ X,
    ∃ P : ∀ l : Blk, DoubleActivity n σ hσ {l},
      Lift n L ε D.cov u z U P ∧ Fluct.Admissible L h₀ κ α₀ U P := by
  have he (l : Blk) (ζ : Field σ hσ {l}) : Reg n (oneP L ε D.cov u z l ζ) :=
    single_reg H.hs _ _ _ _ _ _
  let U := fun X ζ => (H.act_reg z X ζ).choose
  let P := fun l ζ => (he l ζ).choose
  have hu : Lift n L ε D.cov u z U P :=
    ⟨fun X ζ => (H.act_reg z X ζ).choose_spec,fun l ζ => (he l ζ).choose_spec⟩
  obtain ⟨r,hr⟩ := fits_any false H.hd.1 η z
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H.input_bound T hr)
  rw [← hu.total false] at hf
  obtain ⟨hf₁,hf₂⟩ := ENNReal.add_ne_top.mp hf
  refine ⟨U,P,hu,fun X hx ζ φ => ?_,fun X _ φ => ?_,fun l _ φ => ?_,?_,?_⟩
  · rw [hu.left]; exact H.supported z X hx ζ φ
  · simp only [hu.left]; exact H.act_meas z X φ
  · simp only [hu.right]; exact single_meas H.hs _ _ _ _ _ φ
  · exact fun X hx => ne_top_of_le_ne_top hf₁ (le_polymerNorm H.ho.pos le_rfl hx _)
  · exact fun l hl => ne_top_of_le_ne_top hf₂ (le_iSup (fun x : {x : Blk // x.lev = 0} =>
      Fluct.size false n h₀ κ α₀ (fun ζ φ => P x.val ζ φ)) ⟨l,hl⟩)

theorem entire (ho : Odd L) (hX : IsPoly L 1 X) :
    EntireJet n (fun z => path L ho ε D.cov M.P u z X) := by
  refine path_entire ho H.hs one_pos H.hp H.hk ?_ H.dom H.nonneg_dim hX
  intro z _
  obtain ⟨U,P,hu,hp⟩ := H.build T z
  exact ⟨U,P,hu.data,hp⟩

end Setup

/-- 同一次选参供两种输入使用，允许指定涨落界所需的常数下界。 -/
theorem setup_uniform (hn : 9 ≤ n) (hs : 4 ≤ σ) (h₁ : 0 < K₁) (ha : 0 < A)
    (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ) (hb : 10*κ ≤ GaussianSquare.budget K₁ σ) :
    ∃ c₀ > 0, ∀ cmin > 0, ∀ L : ℕ, Odd L → 180 ≤ L → ∀ B : ℝ,
    ∃ K₀ > 0, ∃ Cₗ > 0, B ≤ Cₗ ∧ ∃ Kᵥ G : ℝ, ∃ d₀ > 0,
    ∀ {ε d c δ η : ℝ} {hσ : 2 ≤ σ}, c ∈ Set.Icc cmin c₀ →
    ε ∈ Set.Ioc (0:ℝ) (1/5) → (L:ℝ)^ε ≤ 2 → d ∈ Set.Ioc (0:ℝ) d₀ →
    δ ∈ Set.Icc (0:ℝ) (1/6) → η ∈ Set.Icc (0:ℝ) (3/16) →
    ∀ (D : CovarianceData K₁ σ L ε) (M : FluctuationLaw D) (u : StepInput σ hσ),
    InStepRange n L A A κ c ε d δ η u →
    Setup n σ L hσ K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η D M u := by
  obtain ⟨cmax,hmax,H⟩ := local_box n σ hs h₁ ha hk hk' hb
  have hcap := (Stability.cap_bounds n (control K₁ A)).1
  refine ⟨min cmax (Stability.cap n (control K₁ A)),by positivity,?_⟩
  intro cmin hc L ho hl B
  obtain ⟨K₀,h₀,Kᵥ,C,G,s,hs',ht⟩ := H cmin hc L ho.pos
  obtain ⟨s',hs'',hread⟩ := readout_threshold n L cmin A
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  let Cₗ := max C (max 1 B)
  have hcₗ : 0 < Cₗ := one_pos.trans_le ((le_max_left ..).trans (le_max_right ..))
  refine ⟨K₀,h₀,Cₗ,hcₗ,(le_max_right ..).trans (le_max_right ..),Kᵥ,G,
    min (min s s') (Stability.cap n (control K₁ A)^4/(L:ℝ)^4),by positivity,?_⟩
  intro ε d c δ η hσ hcc he hLe hd hδ hη D M u hu
  obtain ⟨h₁',h₂⟩ := le_min_iff.mp hcc.2
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hd.2
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₃
  obtain ⟨hd',_,hq,hm⟩ := hread d ⟨hd.1,h₆⟩
  exact ⟨hn,hs,ho,hl,h₁,h₀,ha,hk,hk',hb,hc.trans_le hcc.1,he,hLe,⟨hd.1,hd'⟩,hη,hδ.2,
    hm,h₂,(le_div_iff₀ (by positivity)).mp h₄,
    Readout.ratio hn ho.pos ⟨he.1,by linarith [he.2]⟩ hc hcc.1 ⟨hd.1,hd'⟩ hq,
    ht ⟨hcc.1,h₁'⟩ he hLe ⟨hd.1,h₅⟩ Cₗ (le_max_left ..) D M,hu⟩

end
end ConformalPhi4.BMS.Order.Interpolation
