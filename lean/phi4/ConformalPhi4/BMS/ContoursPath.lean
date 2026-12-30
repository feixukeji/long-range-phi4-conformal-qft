import ConformalPhi4.BMS.ContoursDisk

/-! 把辅助路径写成 B9 的输出再作 B11 抽取。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling StepReg Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk}
    {K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η C b : ℝ} {star : Bool} {z : ℂ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}
    {U : ∀ X, DoubleActivity n σ hσ X} {P : ∀ l : Blk, DoubleActivity n σ hσ {l}}
    {S : ∀ X, Activity n σ hσ X} {F : ∀ (_ : Finset Blk) (l : Blk), Activity n σ hσ {l}}
local notation "h₀" => activityRadius c d
local notation "α₀" => fluctuationStrength L ε κ'

def AverageBound (n L : ℕ) (C b : ℝ) :=
  ∀ {σ : ℕ} {hσ : 2 ≤ σ} {K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η : ℝ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D} {u : StepInput σ hσ}
    {U : ∀ X, DoubleActivity n σ hσ X} {P : ∀ l : Blk, DoubleActivity n σ hσ {l}},
    Setup n σ L hσ K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η D M u → C ≤ Cₗ →
    Fluct.Admissible L (activityRadius c d) κ (fluctuationStrength L ε κ') U P →
    ∀ (ho : Odd L) (star : Bool),
    let w := width star L ε c d
    let a := Fluct.total star L w κ (fluctuationStrength L ε κ') U P
    a ≤ ENNReal.ofReal b →
    polymerNorm L 1 4 (fun X => Extract.charge n w κ star X
      (fluctuationFor n L ho ε D.cov M.P u.g u.m U P X)) ≤ ENNReal.ofReal Cₗ * a

lemma average_uniform (n : ℕ) : ∃ N : ℕ, 180 ≤ N ∧ ∀ L : ℕ, Odd L → N ≤ L →
    ∃ C : ℝ, ∃ b > 0, AverageBound n L C b := by
  obtain ⟨N,_,hN⟩ := fluctuation_uniform n 4
  refine ⟨max 180 N,le_max_left ..,?_⟩
  intro L ho hl
  obtain ⟨C,_,b,hb,H⟩ := hN L ho (le_trans (le_max_right ..) hl)
  refine ⟨C,b,hb,?_⟩
  intro σ hσ K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η D M u U P s hc had ho' star
  have h := H hσ s.hs s.h₁ s.hk s.hb s.hk' s.hc s.hd.1 s.he hc hb le_rfl D M
    s.est u.g u.m s.coup U P had.support had.kmeas had.pmeas
  cases star
  · exact h.1
  · exact h.2 had.kfin had.pfin

namespace Setup
variable (H : Setup n σ L hσ K₁ K₀ Kᵥ Cₗ G A κ κ' c ε d δ η D M u)
include H

lemma inside_path (ho : Odd L) (hz : IsPoly L 1 Z) (φ : Field σ hσ Z)
    (hu : Lift n L ε D.cov u z U P) (hx : X ⊆ Z) :
    fluctStep L M.P (kids L (nb Z)) (fineWeight ho ε D.cov u.g u.m φ)
      (inputAt ho ε D.cov u z φ) (singleAt ho ε D.cov u z φ) X =
      fluctuationFor n L ho ε D.cov M.P u.g u.m U P X (restrictField hx φ) := by
  by_cases hX : IsPoly L 1 X
  · simp only [fluctuationFor,if_pos hX]
    refine fluctuation_local ho (nb_lev hz.2) (hx.trans (self_nb _)) M.P ?_ ?_ ?_
    · intro x hy
      rw [fineWeight,dif_pos (hx hy),dif_pos hy]
      rfl
    · intro Y hy
      funext ζ
      rw [inputAt,dif_pos (fun _ h => hx (hy _ h)),dif_pos hy,hu.left]
      rfl
    · intro x hy
      funext ζ
      rw [singleAt,dif_pos (hx hy),dif_pos hy,hu.right]
      rfl
  · simp only [fluctuationFor,if_neg hX]
    refine fluctuation_disconnected ho _ _ _ _ _ ?_ (fun h => hX ⟨h,fun _ hm => hz.2 _ (hx hm)⟩)
    intro Y hn
    funext ζ
    unfold inputAt
    split
    · exact H.supported z Y (fun h => hn h.1) _ _
    · rfl

lemma average_activity (ho : Odd L) (had : Fluct.Admissible L h₀ κ α₀ U P) :
    ∃ S : ∀ X, Activity n σ hσ X,
    (∀ X, (S X).toFun = fluctuationFor n L ho ε D.cov M.P u.g u.m U P X) ∧
    SupportedOnPolymers L 1 (fun X => (S X).toFun) := by
  have h (X) : Reg n (fluctuationFor n L ho ε D.cov M.P u.g u.m U P X) := by
    by_cases hx : IsPoly L 1 X
    · exact fluct_reg ho H.hs H.hp H.hk H.nonneg_dim had H.dom D.cov u.g u.m hx
    · rw [show fluctuationFor n L ho ε D.cov M.P u.g u.m U P X = fun _ => 0 by
        funext φ; simp only [fluctuationFor,if_neg hx]]
      exact Reg.const _
  refine ⟨fun X => (h X).choose,fun X => (h X).choose_spec,?_⟩
  intro X hx φ
  refine (congrFun (h X).choose_spec φ).trans ?_
  simp only [fluctuationFor,if_neg hx]

lemma counter_activity (z : ℂ) : ∃ F : ∀ (_ : Finset Blk) (l : Blk), Activity n σ hσ {l},
    ∀ W l (φ : Field σ hσ {l}), vacuum L ε D.cov M.P u z W l + F W l φ =
      counter L ε D.cov M.P u z W φ := by
  have h (W l) : Reg n (fun φ : Field σ hσ {l} =>
      counter L ε D.cov M.P u z W φ - vacuum L ε D.cov M.P u z W l) := by
    have hq := extractQ_reg n (trace_bound_uniform (hσ := hσ) (X := {l}) H.hs)
      D H.ho.pos (((L:ℝ)^ε:ℝ)*u.g) W
    have hr := extractR_reg n (trace_bound_uniform (hσ := hσ) (X := {l}) H.hs)
      H.ho (scalingDimension ε) W (stepRCoef L ε D.cov M.P u)
    exact (((Reg.const _).mul hq).add ((Reg.const _).mul hr)).sub (Reg.const _)
  refine ⟨fun W l => (h W l).choose,?_⟩
  intro W l φ
  exact (congrArg (_ + ·) (congrFun (h W l).choose_spec φ)).trans (add_sub_cancel ..)

lemma path_eq (ho : Odd L) (hu : Lift n L ε D.cov u z U P)
    (hs : ∀ X, (S X).toFun = fluctuationFor n L ho ε D.cov M.P u.g u.m U P X)
    (hf : ∀ W l (φ : Field σ hσ {l}), vacuum L ε D.cov M.P u z W l + F W l φ =
      counter L ε D.cov M.P u z W φ) :
    path L ho ε D.cov M.P u z =
      extractionFor n L ε D.cov u.g u.m S (vacuum L ε D.cov M.P u z) (fun W l => (F W l).toFun) := by
  funext Y φ
  by_cases hy : IsPoly L 1 Y
  swap
  · simp only [path,extractionFor,if_neg hy]
  let f := fun W l => if h : l ∈ Y then
    counter L ε D.cov M.P u z W (restrictField (singleton_subset_iff.mpr h) φ) else 0
  let e := fun l => ∑ W ∈ sm L l, vacuum L ε D.cov M.P u z W l
  have he : path L ho ε D.cov M.P u z Y φ =
      finiteStep L M.P (nb Y) (fineWeight ho ε D.cov u.g u.m φ)
        (inputAt ho ε D.cov u z φ) (singleAt ho ε D.cov u z φ) f e Y := by
    rw [path]; simp only [if_pos hy]; rfl
  rw [he,finiteStep,image_kids ho (i := 0) (nb_lev hy.2),
    blocked_fineWeight ho ε D.cov u.g u.m hy.2 φ]
  simp only [extractionFor,if_pos hy,hf]
  refine extractStep_local _ _ _ _ _ fun X hx => ?_
  rw [dif_pos hx,hs]
  exact H.inside_path ho hy φ hu hx

end Setup
end
end ConformalPhi4.BMS.Order.Interpolation
