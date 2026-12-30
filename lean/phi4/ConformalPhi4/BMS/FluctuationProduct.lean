import ConformalPhi4.BMS.FluctuationIntegral
import ConformalPhi4.BMS.TaylorField
import ConformalPhi4.WardJointLabels

/-! 在占据集上构造相容族的被积函数。全场和零场采用相同的乘积，
局部可积支配始终只用各因子的全场范数。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Fluct
open Flow Flow.FC Tiling Classical Polymer Reblock Joint
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4500

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {h r κ α : ℝ}

section Jet
variable {f g : Field σ hσ X → ℂ}
local notation "V" => Field σ hσ X

lemma jet_mul (hh : 0 ≤ h) (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (φ : V) :
    fieldJet n h (fun ψ => f ψ * g ψ) φ ≤ fieldJet n h f φ * fieldJet n h g φ := by
  let p := directionNorm σ hσ X
  let a := fun i : ℕ => ENNReal.ofReal (h^i / i.factorial) * jetCoeff p f φ i
  let b := fun i : ℕ => ENNReal.ofReal (h^i / i.factorial) * jetCoeff p g φ i
  refine le_trans (b := ∑ j ∈ range (n+1), ∑ i ∈ range (j+1), a i * b (j-i)) ?_ ?_
  · refine sum_le_sum fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    refine (mul_le_mul_of_nonneg_left (jetCoeff_mul_le (n := j) p (hf.of_le (by exact_mod_cast hj'))
      (hg.of_le (by exact_mod_cast hj')) φ) zero_le).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc,jetCost_mul (Nat.le_of_lt_succ (mem_range.mp hi)) hh]
    exact mul_mul_mul_comm _ _ _ _
  · rw [sum_range_diag_flip (n+1) (fun i j => a i * b j)]
    unfold fieldJet
    rw [sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))

lemma jet_sum {ι : Type} (S : Finset ι) (F : ι → V → ℂ)
    (hs : ∀ i ∈ S, ContDiff ℝ n (F i)) (h : ℝ) (φ : V) :
    fieldJet n h (fun ψ => ∑ i ∈ S, F i ψ) φ ≤ ∑ i ∈ S, fieldJet n h (F i) φ := by
  unfold fieldJet
  rw [sum_comm (s := S)]
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have he (i) (hi : i ∈ S) : ContDiffAt ℝ j (F i) φ :=
    ((hs i hi).of_le (by exact_mod_cast hj')).contDiffAt
  rw [iteratedFDeriv_fun_sum_apply he,← mul_sum]
  refine mul_le_mul_of_nonneg_left (iSup_le fun v => ?_) zero_le
  rw [_root_.sum_apply]
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  exact sum_le_sum fun _ _ => sharp_eval_le _ _ fun i => (v i).property

lemma jet_const (n : ℕ) (φ : V) (h : ℝ) (z : ℂ) :
    fieldJet n h (fun _ => z) φ ≤ ENNReal.ofReal ‖z‖ := by
  unfold fieldJet
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,ENNReal.ofReal_one,one_mul]
    exact iSup_le fun _ => by simp
  · intro j _ hj
    simp [iteratedFDeriv_const_of_ne hj,sharp]

lemma smooth_prod {ι : Type} (S : Finset ι) (F : ι → V → ℂ)
    (hs : ∀ i ∈ S, ContDiff ℝ n (F i)) : ContDiff ℝ n (fun ψ => ∏ i ∈ S, F i ψ) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact contDiff_const
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (hs _ (mem_insert_self ..)).mul (ih (fun j hj => hs j (mem_insert_of_mem hj)))

lemma jet_prod {ι : Type} (S : Finset ι) (F : ι → V → ℂ)
    (hs : ∀ i ∈ S, ContDiff ℝ n (F i)) (hh : 0 ≤ h) (φ : V) :
    fieldJet n h (fun ψ => ∏ i ∈ S, F i ψ) φ ≤ ∏ i ∈ S, fieldJet n h (F i) φ := by
  induction S using Finset.induction_on with
  | empty => simpa using jet_const n φ h 1
  | @insert i S hi ih =>
    have ht := fun j hj => hs j (mem_insert_of_mem hj)
    simp only [prod_insert hi]
    exact (jet_mul hh (hs _ (mem_insert_self ..)) (smooth_prod S F ht) φ).trans
      (mul_le_mul_of_nonneg_left (ih ht) zero_le)

lemma jet_pull (T : Field σ hσ Y →L[ℝ] V)
    (ht : ∀ v, directionNorm σ hσ Y v ≤ 1 → directionNorm σ hσ X (T v) ≤ 1)
    (hf : ContDiff ℝ n f) (h : ℝ) (φ : Field σ hσ Y) :
    fieldJet n h (f ∘ T) φ ≤ fieldJet n h f (T φ) := by
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ zero_le
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [T.iteratedFDeriv_comp_right hf φ (by exact_mod_cast hj')]
  refine iSup_le fun v => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact sharp_eval_le _ _ fun i => ht _ (v i).property

end Jet

def evalAt (star : Bool) (φ : Field σ hσ X) := if star then 0 else φ
def reg (star : Bool) (κ α : ℝ) (ζ φ : Field σ hσ X) :=
  if star then fluctReg κ α ζ else jointReg κ α ζ φ
def size (star : Bool) (n : ℕ) (r κ α : ℝ) (F : Kernel σ hσ X) :=
  if star then fluctNorm n r κ α F else jointNorm n r κ α F

lemma reg_pos (star : Bool) (κ α : ℝ) (ζ φ : Field σ hσ X) : 0 < reg star κ α ζ φ := by
  cases star <;> simp only [reg,jointReg,fluctReg,largeReg,Bool.false_eq_true,if_false,if_true] <;>
    positivity

lemma jet_size (star : Bool) (n : ℕ) (r κ α : ℝ) (F : Kernel σ hσ X) (ζ φ : Field σ hσ X) :
    fieldJet n r (F ζ) (evalAt star φ) ≤ size star n r κ α F * ENNReal.ofReal (reg star κ α ζ φ) := by
  rw [← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (reg_pos ..)).ne' ENNReal.ofReal_ne_top]
  cases star
  · exact le_iSup_of_le ζ (le_iSup_of_le φ le_rfl)
  · exact le_iSup_of_le ζ le_rfl

def data (K : ∀ X, DoubleActivity n σ hσ X) (P : ∀ l : Blk, DoubleActivity n σ hσ {l}) :
    ∀ i : Label, Kernel σ hσ (site i)
  | .inl X => fun ζ => (K X ζ).toFun
  | .inr l => fun ζ => (P l ζ).toFun

variable {K : ∀ X, DoubleActivity n σ hσ X} {P : ∀ l : Blk, DoubleActivity n σ hσ {l}}
  {S : Finset Label}

def sample (K : ∀ X, DoubleActivity n σ hσ X) (P : ∀ l : Blk, DoubleActivity n σ hσ {l})
    (S : Finset Label) (ζ : Sm) :=
  pieces (data K P) S (restrictSmooth σ hσ (occ S) ζ)

lemma data_smooth (i : Label) (ζ : Field σ hσ (site i)) :
    ContDiff ℝ n (data K P i ζ) := by
  cases i with
  | inl X => exact (K X ζ).smooth
  | inr l => exact (P l ζ).smooth

lemma piece_smooth (ζ : Field σ hσ (occ S)) (i : Label) (hi : i ∈ S) :
    ContDiff ℝ n (piece (data K P) i ζ) := by
  let R : Field σ hσ (occ S) →L[ℝ] Field σ hσ (site i) :=
    ⟨_,continuous_restrictField (subset_site hi)⟩
  rw [show piece (data K P) i ζ = data K P i (R ζ) ∘ R from
    funext fun _ => dif_pos (subset_site hi)]
  exact (data_smooth _ _).comp R.contDiff

private def cell (star : Bool) (κ α : ℝ) (ζ φ : Field σ hσ X) (x : Blk) :=
  if star then regBlock κ ζ x * massBlock α ζ x else block κ α ζ φ x

private lemma cell_nn (star : Bool) (κ α : ℝ) (ζ φ : Field σ hσ X) (x : Blk) :
    0 ≤ cell star κ α ζ φ x := by
  unfold cell block regBlock massBlock
  split_ifs <;> positivity

private lemma reg_prod (star : Bool) (κ α : ℝ) (ζ φ : Field σ hσ Y) (hi : X ⊆ Y) :
    reg star κ α (restrictField hi ζ) (restrictField hi φ) =
      ∏ x ∈ X, cell star κ α ζ φ x := by
  cases star
  · exact joint_restrict κ α ζ φ hi
  · simp only [reg,cell,if_true,fluctReg,reg_restrict,mass_restrict,prod_mul_distrib]

theorem sample_jet (ho : Odd L) (hc : Ok (Tch L) S)
    (star : Bool) (hr : 0 < r) (ζ : Sm) (φ : Field σ hσ (occ S))
    {N : Label → ℝ≥0∞} (hn : ∀ i ∈ S, size star n r κ α (data K P i) ≤ N i) :
    fieldJet n r (sample K P S ζ) (evalAt star φ) ≤
      (∏ i ∈ S, N i) * ENNReal.ofReal (reg star κ α (restrictSmooth σ hσ (occ S) ζ) φ) := by
  let z := restrictSmooth σ hσ (occ S) ζ
  have he : reg star κ α z φ = ∏ i ∈ S, ∏ x ∈ site i, cell star κ α z φ x := by
    rw [← prod_biUnion (site_disjoint ho.pos hc),sites]
    exact reg_prod star κ α z φ (Subset.refl _)
  refine (jet_prod S _ (piece_smooth (K := K) (P := P) z) hr.le _).trans ?_
  rw [he,ENNReal.ofReal_prod_of_nonneg (fun _ _ => prod_nonneg fun _ _ => cell_nn ..),
    ← prod_mul_distrib]
  refine prod_le_prod' fun i hi => ?_
  have hy := subset_site hi
  let R : Field σ hσ (occ S) →L[ℝ] Field σ hσ (site i) := ⟨_,continuous_restrictField hy⟩
  have hf : piece (data K P) i z = data K P i (restrictField hy z) ∘ R :=
    funext fun _ => dif_pos hy
  have hR : R (evalAt star φ) = evalAt star (restrictField hy φ) := by
    cases star
    · rfl
    · exact map_zero R
  rw [hf,← reg_prod star κ α z φ hy]
  refine (jet_pull R (fun v hv => (direction_restrictField hy v).trans hv)
    (data_smooth i _) r _).trans ?_
  rw [hR]
  exact (jet_size star n r κ α _ _ _).trans (mul_le_mul_of_nonneg_right (hn i hi) zero_le)

structure Admissible (L : ℕ) (h κ α : ℝ) (K : ∀ X, DoubleActivity n σ hσ X)
    (P : ∀ l : Blk, DoubleActivity n σ hσ {l}) : Prop where
  support : ∀ X, ¬ IsPoly L 0 X → ∀ ζ φ, K X ζ φ = 0
  kmeas : ∀ X, IsPoly L 0 X → ∀ φ : Field σ hσ X,
    Measurable (fun ζ : Sm => K X (restrictSmooth σ hσ X ζ) φ)
  pmeas : ∀ l : Blk, l.lev = 0 → ∀ φ : Field σ hσ {l},
    Measurable (fun ζ : Sm => P l (restrictSmooth σ hσ {l} ζ) φ)
  kfin : ∀ X, IsPoly L 0 X → jointNorm n h κ α (fun ζ φ => K X ζ φ) ≠ ⊤
  pfin : ∀ l : Blk, l.lev = 0 → jointNorm n h κ α (fun ζ φ => P l ζ φ) ≠ ⊤

def kSize (star : Bool) (r κ α : ℝ) (K : ∀ X, DoubleActivity n σ hσ X) (X : Finset Blk) :=
  size star n r κ α (fun ζ φ => K X ζ φ)
def pSize (star : Bool) (r κ α : ℝ) (P : ∀ l : Blk, DoubleActivity n σ hσ {l}) :=
  ⨆ l : {l : Blk // l.lev = 0}, size star n r κ α fun ζ φ => P l.val ζ φ

namespace Admissible
variable (H : Admissible L h κ α K P)
include H

lemma zero (star : Bool) (r : ℝ) (X : Finset Blk) (hx : ¬ IsPoly L 0 X) :
    kSize star r κ α K X = 0 := by
  have he : (fun ζ φ => K X ζ φ) = fun _ _ => 0 := funext fun ζ => funext (H.support X hx ζ)
  rw [kSize,he]
  cases star <;> simp [size,fluctNorm,jointNorm,zeroFieldNorm,fieldJet,
    show ∀ k, iteratedFDeriv ℝ k (fun _ : Field σ hσ X => (0:ℂ)) = 0 from
      fun k => by cases k <;> simp,sharp]

lemma finite (hy : ∀ x ∈ occ S, x.lev = 0) (i : Label) (hi : i ∈ S) :
    size false n h κ α (data K P i) ≠ ⊤ := by
  cases i with
  | inl X =>
    by_cases hx : IsPoly L 0 X
    · exact H.kfin X hx
    · exact (H.zero false h X hx).trans_ne ENNReal.zero_ne_top
  | inr l => exact H.pfin l (hy l (mem_union_right _ (mem_toRight.mpr hi)))

lemma measurable (hy : ∀ x ∈ occ S, x.lev = 0) (φ : Field σ hσ (occ S)) :
    Measurable (fun ζ => sample K P S ζ φ) := by
  unfold sample pieces
  refine Finset.measurable_prod _ fun i hi => ?_
  have hsub := subset_site hi
  simp only [piece,dif_pos hsub,restrictField_restrictSmooth]
  cases i with
  | inl X =>
    by_cases hx : IsPoly L 0 X
    · exact H.kmeas X hx _
    · have hs : X ⊆ occ S := hsub
      have he : (fun ζ => K X (restrictSmooth σ hσ X ζ) (restrictField hs φ)) =
          fun _ => (0:ℂ) := funext fun ζ => H.support X hx _ _
      exact (show Measurable (fun ζ => K X (restrictSmooth σ hσ X ζ) (restrictField hs φ)) by
        rw [he]; exact measurable_const)
  | inr l => exact H.pmeas l (hy l (mem_union_right _ (mem_toRight.mpr hi))) _

end Admissible

lemma data_size (hy : ∀ x ∈ occ S, x.lev = 0) (star : Bool) (r κ α : ℝ) (i : Label) (hi : i ∈ S) :
    size star n r κ α (data K P i) ≤ charge (kSize star r κ α K) (pSize star r κ α P) i := by
  cases i with
  | inl X => exact le_rfl
  | inr l =>
    exact le_iSup (fun x : {x : Blk // x.lev = 0} => size star n r κ α
      (fun ζ φ => P x.val ζ φ)) ⟨l,hy l (mem_union_right _ (mem_toRight.mpr hi))⟩

lemma weak_sample {μ : Measure Sm} (ho : Odd L) (hc : Ok (Tch L) S)
    (hs : 4 ≤ σ) (hh : 0 < h) (hk : 0 < κ) (H : Admissible L h κ α K P)
    (hy : ∀ x ∈ occ S, x.lev = 0)
    (hi : Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ (occ S) ζ)) μ) :
    WeakJets μ n (sample K P S) := by
  let R := restrictSmooth σ hσ (occ S)
  let N := fun i => size false n h κ α (data K P i)
  let a := ∏ i ∈ S, N i
  have ha : a ≠ ⊤ := ENNReal.prod_ne_top fun i hi => H.finite hy i hi
  refine weak_of_jet (trace_bound_uniform hs) hh
    (fun ζ => smooth_prod S _ (piece_smooth (K := K) (P := P) (R ζ)))
    (fun φ => (H.measurable hy φ).aestronglyMeasurable) ?_
  intro x
  obtain ⟨D,hD,hu⟩ := largeReg_locally_bounded (by positivity : 0 ≤ 3*κ) x
  refine ⟨_,hu,_,(hi.mul_const D).const_mul a.toReal,
    fun _ => by unfold fluctReg largeReg; positivity,fun ζ φ hφ => ?_⟩
  have he : jointReg κ α (R ζ) φ ≤ fluctReg (3*κ) α (R ζ) * largeReg (3*κ) φ := by
    simp only [jointReg,fluctReg,largeReg,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (GaussianSquare.grad_add (R ζ) φ) hk.le]
  refine (sample_jet ho hc false hh ζ φ (N := N) (K := K) (P := P)
    (fun _ _ => le_rfl)).trans ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ha]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (he.trans
    (mul_le_mul_of_nonneg_left hφ (by unfold fluctReg largeReg; positivity)))) zero_le

end
end ConformalPhi4.BMS.Order.Fluct
