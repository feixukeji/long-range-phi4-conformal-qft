import ConformalPhi4.BMS.FluctuationProduct
import ConformalPhi4.BMS.FluctuationRoots
import ConformalPhi4.BMS.Potential

/-! B9 的单族估计与有限层求和。积分只在占据集上使用调节子，
未占据的部分先精确变换成粗块势再用稳定性。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Fluct
open Flow Flow.FC Tiling Classical Polymer Reblock Extraction Cluster ActBound Joint
open private PotentialEstimate.minus_potential PotentialEstimate.piece_formula
  PotentialEstimate.quartic_nonneg from ConformalPhi4.BMS.Potential
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {σ L n : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {S : Finset Label}
  {e h t r κ α : ℝ} {D : Cov} {μ : Measure Sm} {g m : ℂ}
  {K : ∀ X, DoubleActivity n σ hσ X} {P : ∀ l : Blk, DoubleActivity n σ hσ {l}}

def target (star : Bool) (κ : ℝ) (φ : Field σ hσ X) :=
  if star then 1 else largeReg κ φ

def output (star : Bool) (n : ℕ) (r κ : ℝ) (f : Field σ hσ X → ℂ) :=
  if star then zeroFieldNorm n r f else fieldNorm n r κ f

structure Bounds (star : Bool) (n σ L : ℕ) (hσ : 2 ≤ σ) (e h r κ α : ℝ)
    (D : Cov) (μ : Measure Sm) (g m : ℂ) : Prop where
  hs : 4 ≤ σ
  hl : 180 ≤ L
  he : e ≤ 1/5
  hh : 0 < h
  hr : 0 < r
  hk : 0 < κ
  dom : ∀ X, (∀ x ∈ X, x.lev = 0) →
    Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ X ζ)) μ
  moment : ∀ X, (∀ x ∈ X, x.lev = 0) → ∀ φ : Field σ hσ X,
    let f := fun ζ => reg star κ α (restrictSmooth σ hσ X ζ) φ
    Integrable f μ ∧ (∫ ζ, f ζ ∂μ) ≤ 2^X.card * target star (3*κ) φ
  stable : ∀ Z, IsPoly L 1 Z → ∀ X, ∀ φ : Field σ hσ Z,
    fieldJet n r (fun ψ => uncovered L e D g m X ψ) φ ≤ 2^Z.card

private lemma uncovered_smooth (ho : Odd L) (hs : 4 ≤ σ) (n : ℕ) (X : Finset Blk) :
    ContDiff ℝ n (fun φ : Field σ hσ Z => uncovered L e D g m X φ) := by
  have hy : MeasurableSet (blockRegion Z \ scaledRegion L X) :=
    (region_meas _).diff (scaled_meas ho.pos X)
  unfold uncovered
  apply ContDiff.cexp
  rw [PotentialEstimate.minus_potential]
  exact ContDiff.sum fun x _ => (PotentialEstimate.piece_formula (trace_bound_uniform hs) hy _ _ _ x n).1

def index (L : ℕ) (Z : Finset Blk) :=
  ((labels L (nb Z)).powerset.filter (Conn (tch (Tch L) (cl (up (L := L)))))).filter
    (fun S => supp (cl (up (L := L))) S = Z)

def term (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ)
    (K : ∀ X, DoubleActivity n σ hσ X) (P : ∀ l : Blk, DoubleActivity n σ hσ {l})
    (Z : Finset Blk) (S : Finset Label) (φ : Field σ hσ Z) :=
  let d := scalingDimension e
  let fine := fun (x : Blk) => up (L := L) x ∈ Z
  let pull := fun (x : Blk) (hx : fine x) =>
    shrinkField ho d (X := {x}) (fun _ hy => (mem_singleton.1 hy).symm ▸ hx) φ
  wgt (up (L := L)) (Tch L) (kids L (nb Z)) (fun a : Sm → ℂ => ∫ ζ, a ζ ∂μ)
    (fun x => if hx : fine x then Complex.exp (-potential Set.univ g m (ctAt L e D) (pull x hx)) else 1)
    (fun X ζ => if hX : ∀ x ∈ X, fine x then
      K X (restrictSmooth σ hσ X ζ) (shrinkField ho d hX φ) else 0)
    (fun l ζ => if hl : fine l then P l (restrictSmooth σ hσ {l} ζ) (pull l hl) else 0) S

variable {ho : Odd L}

lemma step_eq (hz : IsPoly L 1 Z) :
    fluctuationFor n L ho e D μ g m K P Z = fun φ => ∑ S ∈ index L Z, term ho e D μ g m K P Z S φ := by
  funext φ
  simp only [fluctuationFor,if_pos hz]
  rfl

lemma term_eq (hz : IsPoly L 1 Z) (he : supp (cl (up (L := L))) S = Z)
    (hc : Ok (Tch L) S) :
    term ho e D μ g m K P Z S = fun φ =>
      (∫ ζ, sample K P S ζ (shrinkField ho (scalingDimension e)
        (fun _ h => he ▸ mem_supp_cl h) φ) ∂μ) * uncovered L e D g m (occ S) φ := by
  have hu : units (up (L := L)) (kids L (nb Z)) Z = kids L Z := by
    ext x
    rw [units,mem_filter,mem_kids ho (i := 0) (nb_lev hz.2),mem_kids ho (i := 0) hz.2]
    exact ⟨And.right,fun h => ⟨self_nb _ h,h⟩⟩
  have hx : ∀ x ∈ occ S, up (L := L) x ∈ Z := fun _ h => he ▸ mem_supp_cl h
  funext φ
  simp only [term,wgt,if_pos hc,he,hu,Extraction.wt,Pi.mul_apply,prod_apply]
  rw [← uncovered_eq ho e D g m hz.2 (fine_subset ho hz he)]
  refine congrArg₂ (· * ·) (integral_congr_ae (ae_of_all _ fun ζ => ?_)) (prod_congr rfl ?_)
  · symm
    simp only [sample,pieces]
    conv_lhs => arg 1; rw [← toLeft_disjSum_toRight (u := S)]
    rw [prod_disjSum]
    refine congrArg₂ (· * ·) (prod_congr rfl fun X hi => ?_) (prod_congr rfl fun x hi => ?_)
    · have hX : X ⊆ occ S := subset_site (mem_toLeft.mp hi)
      have hh : site (.inl X) ⊆ occ S := hX
      rw [piece,dif_pos hh,dif_pos (show ∀ x ∈ X, up (L := L) x ∈ Z from fun x h => hx x (hX h))]
      rfl
    · have hX : x ∈ occ S := mem_union_right _ hi
      have hh : site (.inr x) ⊆ occ S := singleton_subset_iff.mpr hX
      rw [piece,dif_pos hh,dif_pos (hx x hX)]
      rfl
  · intro x h
    have hy := (mem_sdiff.mp h).1
    rw [singleWeight,dif_pos hy,dif_pos ((mem_kids ho (i := 0) hz.2).mp hy)]
    rfl

variable {star : Bool}

lemma pull_bound (ho : Odd L) (hl : 180 ≤ L) (he : e ≤ 1/5) (hk : 0 < κ)
    (hx : ∀ x ∈ X, x.lev = 0) (hz : IsPoly L 1 Z)
    (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    {f : Field σ hσ X → ℂ} (hf : ContDiff ℝ n f) {a : ℝ≥0∞}
    (hb : ∀ ψ, fieldJet n r f (evalAt star ψ) ≤ a * ENNReal.ofReal (target star (3*κ) ψ)) :
    let F := fun φ => f (shrinkField ho (scalingDimension e) hu φ)
    ContDiff ℝ n F ∧ ∀ φ, fieldJet n r F (evalAt star φ) ≤
      a * ENNReal.ofReal (target star κ φ) := by
  let T : Field σ hσ Z →L[ℝ] Field σ hσ X := ⟨_,continuous_shrinkField ho hu (scalingDimension e)⟩
  have hd : 0 ≤ scalingDimension e := by unfold scalingDimension; linarith
  have hL : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have ht (v) (hv : directionNorm σ hσ Z v ≤ 1) : directionNorm σ hσ X (T v) ≤ 1 :=
    (direction_shrinkField ho hu _ v).trans (mul_le_one₀
      (Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr hd)) (apply_nonneg _ _) hv)
  refine ⟨hf.comp T.contDiff, fun φ => (jet_pull T ht hf r _).trans ?_⟩
  rw [show T (evalAt star φ) = evalAt star (T φ) by cases star; rfl; exact map_zero T]
  refine (hb _).trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le)
  cases star
  · exact (regulator_shrink_b0 ho (by omega) he hσ hu hx hz.2 κ hk.le φ).trans
      (regulatorOn_le_large hk.le _ _)
  · exact le_rfl

def bound (star : Bool) (r κ α : ℝ) (K : ∀ X, DoubleActivity n σ hσ X)
    (P : ∀ l : Blk, DoubleActivity n σ hσ {l}) :=
  charge (kSize star r κ α K) (pSize star r κ α P)

lemma avg_term (ho : Odd L) (B : Bounds star n σ L hσ e h r κ α D μ g m)
    (H : Admissible L h κ α K P) (hc : Ok (Tch L) S)
    (hy : ∀ x ∈ occ S, x.lev = 0) (hf : ∀ i, bound star r κ α K P i ≠ ⊤) :
    let F := fun φ => ∫ ζ, sample K P S ζ φ ∂μ
    ContDiff ℝ n F ∧ ∀ φ, fieldJet n r F (evalAt star φ) ≤
      ((n+1:ℝ≥0∞) * (2^(occ S).card * ∏ i ∈ S, bound star r κ α K P i)) *
        ENNReal.ofReal (target star (3*κ) φ) := by
  have J := weak_sample ho hc B.hs B.hh B.hk H hy (B.dom _ hy)
  refine ⟨J.contDiff,fun φ => ?_⟩
  obtain ⟨hi,hi'⟩ := B.moment _ hy φ
  have ha : (∏ i ∈ S, bound star r κ α K P i) ≠ ⊤ := ENNReal.prod_ne_top fun i _ => hf i
  refine (average_bound J B.hr (evalAt star φ) ha hi (fun _ => (reg_pos ..).le)
    (fun ζ => sample_jet ho hc star B.hr ζ φ (data_size hy star r κ α))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_le_ofReal hi') zero_le) zero_le).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  ac_rfl

lemma term_bound (ho : Odd L) (B : Bounds star n σ L hσ e h r κ α D μ g m)
    (H : Admissible L h κ α K P) (hz : IsPoly L 1 Z) (hi : S ∈ index L Z)
    (hk : ∀ X, kSize star r κ α K X ≠ ⊤) (hd : pSize star r κ α P ≠ ⊤) :
    let f := term ho e D μ g m K P Z S
    let k := fun X => (kSize star r κ α K X).toReal
    let d := (pSize star r κ α P).toReal
    ContDiff ℝ n f ∧ ∀ φ, fieldJet n r f (evalAt star φ) ≤ (n+1:ℝ≥0∞) *
      ENNReal.ofReal ((2:ℝ)^Z.card * (if Ok (Tch L) S then ∏ i ∈ S, weight k d i else 0)) *
      ENNReal.ofReal (target star κ φ) := by
  intro f k d
  by_cases hc : Ok (Tch L) S
  swap
  · have h0 : f = fun _ => 0 := by funext φ; simp only [f,term,wgt,if_neg hc]
    rw [h0]
    refine ⟨contDiff_const,fun φ => (jet_const n _ _ _).trans ?_⟩
    simp
  have he : supp (cl (up (L := L))) S = Z := (mem_filter.mp hi).2
  have hy : ∀ x ∈ occ S, x.lev = 0 :=
    fun x hx => kids_level ho (i := 0) hz.2 x (fine_subset ho hz he hx)
  have hu (x) (hx : x ∈ occ S) : up (L := L) x ∈ Z := he ▸ mem_supp_cl hx
  have hf (i) : bound star r κ α K P i ≠ ⊤ := by cases i; exact hk _; exact hd
  obtain ⟨ha,hb⟩ := avg_term ho B H hc hy hf
  obtain ⟨hs,hj⟩ := pull_bound ho B.hl B.he B.hk hy hz hu ha hb
  have hv := uncovered_smooth (D := D) (g := g) (m := m) (Z := Z) (hσ := hσ) (e := e)
    ho B.hs n (occ S)
  unfold f
  rw [term_eq hz he hc,if_pos hc]
  refine ⟨hs.mul hv,fun φ => (jet_mul B.hr.le hs hv _).trans
    ((mul_le_mul (hj φ) (B.stable Z hz (occ S) _) zero_le zero_le).trans_eq ?_)⟩
  have hk' : (fun X => ENNReal.ofReal (k X)) = kSize star r κ α K :=
    funext fun X => ENNReal.ofReal_toReal (hk X)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,
    prod_weight ho.pos hc (show ∀ X, 0 ≤ k X from fun _ => ENNReal.toReal_nonneg)
      (show 0 ≤ d from ENNReal.toReal_nonneg),hk',show ENNReal.ofReal d = _ from ENNReal.ofReal_toReal hd]
  unfold bound
  have rearrange (a b c d e : ℝ≥0∞) : a*(b*c)*d*e = a*(e*(b*c))*d := by ac_rfl
  exact rearrange ..

theorem local_bound (ho : Odd L) (B : Bounds star n σ L hσ e h r κ α D μ g m)
    (H : Admissible L h κ α K P) (hk : ∀ X, kSize star r κ α K X ≠ ⊤)
    (hd : pSize star r κ α P ≠ ⊤) (Z : Finset Blk) (hz : IsPoly L 1 Z) :
    let k := fun X => (kSize star r κ α K X).toReal
    let d := (pSize star r κ α P).toReal
    output star n r κ (fluctuationFor n L ho e D μ g m K P Z) ≤
      (n+1:ℝ≥0∞) * ENNReal.ofReal ((2:ℝ)^Z.card * majorant L (nb Z) k d Z) := by
  intro k d
  let F := term ho e D μ g m K P Z
  have ht (S) (hi : S ∈ index L Z) := term_bound ho B H hz hi hk hd
  let a := (n+1:ℝ≥0∞) * ENNReal.ofReal ((2:ℝ)^Z.card * majorant L (nb Z) k d Z)
  have hj (φ : Field σ hσ Z) :
      fieldJet n r (fluctuationFor n L ho e D μ g m K P Z) (evalAt star φ) ≤
        a * ENNReal.ofReal (target star κ φ) := by
    rw [step_eq hz]
    refine (jet_sum (index L Z) F (fun S hS => (ht S hS).1) r _).trans ?_
    unfold a majorant nact Extraction.act
    rw [mul_sum,ENNReal.ofReal_sum_of_nonneg,mul_sum,sum_mul]
    · exact sum_le_sum fun S hS => (ht S hS).2 φ
    · intro S _
      refine mul_nonneg (by positivity) ?_
      split
      · exact prod_nonneg fun _ _ => cost_real (fun _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg _
      · exact le_rfl
  cases star
  · exact iSup_le fun φ => (ENNReal.div_le_iff
      (ENNReal.ofReal_pos.mpr (show 0 < largeReg κ φ from Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top).mpr (hj φ)
  · simpa only [evalAt,target,if_true,ENNReal.ofReal_one,mul_one] using! hj 0

end
end ConformalPhi4.BMS.Order.Fluct
