import ConformalPhi4.BMS.Potential
import ConformalPhi4.BMS.TaylorField
import ConformalPhi4.WardDisjointProduct
import ConformalPhi4.WardEntire
import ConformalPhi4.WardLayerGas
import ConformalPhi4.PairStep

/-! 附录 A，B11。先对每个抽取变量应用 Schwarz 引理。每个差分在各阶
混合方向上贡献 `2/R`，对阶数求和的损失 `n+1` 计入小集权重。
然后对 `J⁺` 和最终抽取分别作一次钉住求和。 -/

open Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open MeasureTheory Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

namespace Extract
open Extraction Polymer ActBound
open private PotentialEstimate.minus_potential PotentialEstimate.piece_formula
  from ConformalPhi4.BMS.Potential
open private Order.eval_le_jet Order.jet_of_eval from ConformalPhi4.BMS.TaylorJet

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {h R : ℝ}
local notation "V" => Field σ hσ Z

/-- 在每组固定的混合方向上应用单变量 Schwarz 引理。 -/
private lemma difference {F : ℂ → Field σ hσ Z → ℂ} (hf : EntireJet n F)
    (hh : 0 < h) (hR : 1 < R) (φ : V) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ z, ‖z‖ ≤ R → fieldJet n h (F z) φ ≤ ENNReal.ofReal M) :
    fieldJet n h (fun x => F 1 x - F 0 x) φ ≤
      ENNReal.ofReal (((n : ℝ) + 1) * (M * (2 / R))) := by
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  refine Order.jet_of_eval _ φ hh fun j hj v hv => ?_
  let a := h ^ j / (j.factorial : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  let g := fun z => (a : ℂ) * iteratedFDeriv ℝ j (F z) φ v
  have hbd (z) (hz : ‖z‖ ≤ R) : ‖g z‖ ≤ M := by
    unfold g
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
    exact (ENNReal.ofReal_le_ofReal_iff hm).mp ((Order.eval_le_jet _ _ hh hj v hv).trans (hb z hz))
  have he := IterDiff.one_var hR ((hf.diff j hj φ v).const_mul (a : ℂ)).differentiableOn hbd
  rw [fun_iteratedFDeriv_sub_apply ((hf.smooth 1).of_le (by exact_mod_cast hj)).contDiffAt
    ((hf.smooth 0).of_le (by exact_mod_cast hj)).contDiffAt, sub_apply]
  rwa [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha] at he

structure Bound (n : ℕ) (h : ℝ) (φ : V) (f : V → ℂ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  smooth : ContDiff ℝ n f
  jet : fieldJet n h f φ ≤ ENNReal.ofReal a

namespace Bound
variable {φ : Field σ hσ Z} {f g : Field σ hσ Z → ℂ} {a b : ℝ}

lemma mono (hf : Bound n h φ f a) (hab : a ≤ b) : Bound n h φ f b :=
  ⟨hf.nn.trans hab, hf.smooth, hf.jet.trans (ENNReal.ofReal_le_ofReal hab)⟩

lemma const (φ : V) (c : ℂ) : Bound n h φ (fun _ => c) ‖c‖ := by
  refine ⟨norm_nonneg _, contDiff_const, ?_⟩
  unfold fieldJet
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one, one_mul]
    exact iSup_le fun _ => by simp
  · intro j _ hj
    simp [iteratedFDeriv_const_of_ne hj, sharp]

lemma zero (φ : V) : Bound n h φ (fun _ => 0) 0 := by simpa using const (n := n) (h := h) φ 0

lemma mul (hf : Bound n h φ f a) (hg : Bound n h φ g b) (hh : 0 ≤ h) :
    Bound n h φ (fun x => f x * g x) (a * b) := by
  refine ⟨mul_nonneg hf.nn hg.nn, hf.smooth.mul hg.smooth, ?_⟩
  rw [ENNReal.ofReal_mul hf.nn]
  refine le_trans ?_ (mul_le_mul hf.jet hg.jet zero_le zero_le)
  let u := fun i : ℕ => ENNReal.ofReal (h^i / i.factorial) * jetCoeff (directionNorm σ hσ Z) f φ i
  let v := fun i : ℕ => ENNReal.ofReal (h^i / i.factorial) * jetCoeff (directionNorm σ hσ Z) g φ i
  refine le_trans (b := ∑ j ∈ range (n+1), ∑ i ∈ range (j+1), u i * v (j-i)) ?_ ?_
  · refine sum_le_sum fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    refine (mul_le_mul_of_nonneg_left (jetCoeff_mul_le (n := j) (directionNorm σ hσ Z)
      (hf.smooth.of_le (by exact_mod_cast hj')) (hg.smooth.of_le (by exact_mod_cast hj')) φ)
        zero_le).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, jetCost_mul (Nat.le_of_lt_succ (mem_range.mp hi)) hh]
    exact mul_mul_mul_comm _ _ _ _
  · rw [sum_range_diag_flip (n+1) (fun i j => u i * v j)]
    unfold fieldJet
    rw [sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))

lemma sub (hf : Bound n h φ f a) (hg : Bound n h φ g b) :
    Bound n h φ (fun x => f x - g x) (a + b) := by
  refine ⟨add_nonneg hf.nn hg.nn, hf.smooth.sub hg.smooth, ?_⟩
  rw [ENNReal.ofReal_add hf.nn hg.nn]
  refine le_trans ?_ (add_le_add hf.jet hg.jet)
  unfold fieldJet
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← mul_add, fun_iteratedFDeriv_sub_apply (hf.smooth.of_le (by exact_mod_cast hj')).contDiffAt
    (hg.smooth.of_le (by exact_mod_cast hj')).contDiffAt]
  refine mul_le_mul_of_nonneg_left (iSup_le fun v => ?_) zero_le
  rw [sub_apply]
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (sharp_eval_le _ _ (fun i => (v i).property))
    (sharp_eval_le _ _ (fun i => (v i).property))

lemma add (hf : Bound n h φ f a) (hg : Bound n h φ g b) :
    Bound n h φ (fun x => f x + g x) (a + b) := by
  simpa using hf.sub ((zero φ).sub hg)

variable {ι : Type*} {F : ι → Field σ hσ Z → ℂ} {A : ι → ℝ}

lemma sum (s : Finset ι) (hs : ∀ i ∈ s, Bound n h φ (F i) (A i)) :
    Bound n h φ (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (n := n) (h := h) φ
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hs i (mem_insert_self ..)).add (ih fun j hj => hs _ (mem_insert_of_mem hj))

lemma prod (hh : 0 ≤ h) (s : Finset ι) (hs : ∀ i ∈ s, Bound n h φ (F i) (A i)) :
    Bound n h φ (fun x => ∏ i ∈ s, F i x) (∏ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (n := n) (h := h) φ 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hs i (mem_insert_self ..)).mul (ih fun j hj => hs _ (mem_insert_of_mem hj)) hh

lemma restrict {Y : Finset Blk} (hy : Y ⊆ Z) {u : Field σ hσ Y → ℂ}
    (hu : Bound n h (restrictField hy φ) u a) :
    Bound n h φ (fun ψ => u (restrictField hy ψ)) a := by
  let T : V →L[ℝ] Field σ hσ Y := ⟨_, continuous_restrictField hy⟩
  refine ⟨hu.nn, hu.smooth.comp T.contDiff, le_trans ?_ hu.jet⟩
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ zero_le
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  change sharp _ (iteratedFDeriv ℝ j (u ∘ T) φ) ≤ _
  rw [T.iteratedFDeriv_comp_right hu.smooth φ (by exact_mod_cast hj')]
  refine iSup_le fun v => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact sharp_eval_le _ _ fun i => (direction_restrictField hy _).trans (v i).property

end Bound

/-- 对新选中的变量取 `1` 与 `0` 两处之差。空族给出原有的覆盖指数。 -/
private lemma factors {ι : Type} (T : Finset ι) (f : ι → V → ℂ) (u : V → ℂ)
    (hh : 0 < h) (hR : 1 < R) (φ : V) {M : ℝ} (hm : 0 ≤ M)
    (hu : ContDiff ℝ n u) (hf : ∀ i ∈ T, ContDiff ℝ n (f i))
    (hb : ∀ z : ι → ℂ, (∀ i ∈ T, ‖z i‖ ≤ R) →
      fieldJet n h (fun x => Complex.exp (u x + ∑ i ∈ T, z i * f i x)) φ ≤ ENNReal.ofReal M) :
    Bound n h φ (fun x => Complex.exp (u x) * ∏ i ∈ T, (Complex.exp (f i x) - 1))
      (M * (((n : ℝ) + 1) * (2 / R)) ^ T.card) := by
  induction T using Finset.induction_on generalizing u with
  | empty =>
    simp only [sum_empty, add_zero, prod_empty, mul_one, card_empty, pow_zero] at *
    exact ⟨hm, hu.cexp, hb 0 (by simp)⟩
  | @insert i T hi ih =>
    let F := fun z : ℂ => fun x => Complex.exp (u x + z * f i x) *
      ∏ k ∈ T, (Complex.exp (f k x) - 1)
    have hf' (k) (hk : k ∈ T) := hf k (mem_insert_of_mem hk)
    have hi' := hf i (mem_insert_self ..)
    have hF : EntireJet n F := by
      refine ((EntireJet.fixed hu).add ((EntireJet.scalar differentiable_id).mul
        (EntireJet.fixed hi'))).exp.mul (EntireJet.fixed ?_)
      exact contDiff_prod fun k hk => (hf' k hk).cexp.sub contDiff_const
    have hz (w : ℂ) (hw : ‖w‖ ≤ R) :
        fieldJet n h (F w) φ ≤ ENNReal.ofReal (M * (((n : ℝ) + 1) * (2 / R)) ^ T.card) := by
      refine (ih _ (hu.add (contDiff_const.mul hi')) hf' ?_).jet
      intro z hZ
      have hd : ∀ k ∈ insert i T, ‖Function.update z i w k‖ ≤ R := by
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · simpa using hw
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
        exact hZ k hk
      have hu' (x : V) : (∑ k ∈ T, Function.update z i w k * f k x) = ∑ k ∈ T, z k * f k x :=
        sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
      simpa only [sum_insert hi, Function.update_self, hu', add_assoc] using hb _ hd
    have he : (fun x => Complex.exp (u x) * ∏ k ∈ insert i T, (Complex.exp (f k x) - 1)) =
        fun x => F 1 x - F 0 x := by
      funext x
      simp only [F, prod_insert hi, one_mul, zero_mul, Complex.exp_zero, Complex.exp_add]
      ring
    have hp := zero_lt_one.trans hR
    rw [he, card_insert_of_notMem hi]
    refine ⟨by positivity, (hF.smooth 1).sub (hF.smooth 0), ?_⟩
    refine (difference hF hh hR φ (by positivity) hz).trans_eq ?_
    rw [pow_succ]
    congr 1
    ring

abbrev Sets := Finset (Finset Blk)
abbrev Family := Finset (Finset Blk ⊕ Finset Blk)
def rate (n : ℕ) (R : ℝ) := (((n : ℝ) + 1) * 2 * 4 ^ 8) / R

lemma rate_nn (n : ℕ) (hR : 1 < R) : 0 ≤ rate n R := by
  have := zero_lt_one.trans hR
  unfold rate
  positivity

/-- 在 `Z` 上固定场，`d` 记录该场逐块的调节子。 -/
structure Disk (n : ℕ) (h R : ℝ) (φ : V) (S : Sets) (d : Blk → ℝ)
    (v : Blk → V → ℂ) (f : Finset Blk → Blk → V → ℂ) : Prop where
  hp : 0 < h
  rp : 1 < R
  dp : ∀ i, 0 ≤ d i
  small : ∀ W ∈ S, W.card ≤ 8
  base : ∀ i ∈ Z, ContDiff ℝ n (v i)
  shift : ∀ W i, ContDiff ℝ n (f W i)
  stable : ∀ i ∈ Z, ∀ z : Finset Blk → ℂ, (∀ W ∈ S, ‖z W‖ ≤ 2 * R) →
    Bound n h φ (fun x => Complex.exp (v i x + ∑ W ∈ S.filter (fun W => i ∈ W), z W * f W i x))
      (4 * d i)

namespace Disk
variable {φ : Field σ hσ Z} {S T : Sets} {X : Finset Blk} {d : Blk → ℝ}
  {v : Blk → Field σ hσ Z → ℂ} {f : Finset Blk → Blk → Field σ hσ Z → ℂ}

/-- `b = 0, e = 1` 用于 `J⁺`；`b = 1, e = -1` 用于未覆盖块上的逆指数。 -/
theorem cross (H : Disk n h R φ S d v f) (ht : T ⊆ S) (hx : X ⊆ Z) (hu : X ⊆ U T)
    {b e : ℂ} (hb : ‖b‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    Bound n h φ (fun x =>
      (∏ i ∈ X, Complex.exp (v i x + ∑ W ∈ S.filter (fun W => i ∈ W), b * f W i x)) *
        ∏ W ∈ T, (Complex.exp (e * ∑ i ∈ X.filter (· ∈ W), f W i x) - 1))
      (rate n R ^ T.card * ∏ i ∈ X, d i) := by
  let u := fun x => ∑ i ∈ X, (v i x + ∑ W ∈ S.filter (fun W => i ∈ W), b * f W i x)
  let g := fun W : Finset Blk => fun x => e * ∑ i ∈ X.filter (· ∈ W), f W i x
  have du : ContDiff ℝ n u := ContDiff.sum fun i hi =>
    (H.base i (hx hi)).add (ContDiff.sum fun W _ => contDiff_const.mul (H.shift W i))
  have dg (W) : ContDiff ℝ n (g W) :=
    contDiff_const.mul (ContDiff.sum fun i _ => H.shift W i)
  have hd := prod_nonneg (s := X) (fun i _ => H.dp i)
  have hM : 0 ≤ ∏ i ∈ X, 4 * d i := prod_nonneg fun i _ => mul_nonneg (by norm_num) (H.dp i)
  have hb' (z : Finset Blk → ℂ) (hz : ∀ W ∈ T, ‖z W‖ ≤ R) :
      fieldJet n h (fun x => Complex.exp (u x + ∑ W ∈ T, z W * g W x)) φ ≤
        ENNReal.ofReal (∏ i ∈ X, 4 * d i) := by
    let a := fun W => b + if W ∈ T then z W * e else 0
    have ha (W) (_ : W ∈ S) : ‖a W‖ ≤ 2 * R := by
      refine (norm_add_le ..).trans ?_
      split
      next hw =>
        rw [norm_mul]
        linarith [mul_le_of_le_one_right (norm_nonneg (z W)) he, hz W hw, H.rp]
      next => rw [norm_zero]; linarith [H.rp]
    let A := fun i x => Complex.exp (v i x + ∑ W ∈ S.filter (fun W => i ∈ W), a W * f W i x)
    have eq : (fun x => Complex.exp (u x + ∑ W ∈ T, z W * g W x)) =
        fun x => ∏ i ∈ X, A i x := by
      funext x
      unfold A
      rw [← Complex.exp_sum]
      congr 1
      have eqi (i : Blk) :
          (∑ W ∈ S.filter (fun W => i ∈ W), a W * f W i x) =
          (∑ W ∈ S.filter (fun W => i ∈ W), b * f W i x) +
          ∑ W ∈ T, if i ∈ W then z W * e * f W i x else 0 := by
        simp only [a, add_mul, sum_add_distrib, ite_mul, zero_mul]
        rw [← sum_filter, ← sum_filter]
        congr 2
        ext W
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ht h.1, h.2⟩, h.1⟩⟩
      simp_rw [eqi, ← add_assoc]
      rw [sum_add_distrib, sum_comm (s := X) (t := T)]
      simp only [g, sum_filter, mul_sum, mul_ite, mul_zero, mul_assoc, u]
    rw [eq]
    exact (Bound.prod H.hp.le X (F := A) (A := fun i => 4 * d i)
      (fun i hi => H.stable i (hx hi) a ha)).jet
  have hh := factors T g u H.hp H.rp φ hM du (fun W _ => dg W) hb'
  simp only [u, Complex.exp_sum, prod_mul_distrib, prod_const] at hh
  refine hh.mono ?_
  have hc : X.card ≤ 8 * T.card := (card_le_card hu).trans (by
    rw [mul_comm]
    exact card_biUnion_le_card_mul _ _ _ fun W hw => H.small W (ht hw))
  have hp := zero_lt_one.trans H.rp
  rw [mul_right_comm, rate, show (((n : ℝ) + 1) * 2 * 4 ^ 8) / R =
    4 ^ 8 * (((n : ℝ) + 1) * (2 / R)) by ring, mul_pow (4 ^ 8 : ℝ), ← pow_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) (by positivity)) hd

end Disk

/-! 两个范数的共同逐场形式。`star` 时只在零场处取值。 -/

def charge (n : ℕ) (h κ : ℝ) (star : Bool) (Z : Finset Blk) (u : Field σ hσ Z → ℂ) :=
  if star then zeroFieldNorm n h u else fieldNorm n h κ u

lemma charge_le {u : Field σ hσ Z → ℂ} {κ a : ℝ} {star : Bool} :
    charge n h κ star Z u ≤ ENNReal.ofReal a ↔
      ∀ φ, (star = true → φ = 0) → fieldJet n h u φ ≤ ENNReal.ofReal (a * largeReg κ φ) := by
  cases star
  · simp only [charge, Bool.false_eq_true, if_false, false_implies, true_implies, fieldNorm,
      iSup_le_iff]
    refine forall_congr' fun φ => ?_
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr
      (show 0 < largeReg κ φ from Real.exp_pos _)).ne' ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul' (show 0 ≤ largeReg κ φ from (Real.exp_pos _).le)]
  · simp [charge, zeroFieldNorm, largeReg, gradientEnergy]

lemma charge_zero (n : ℕ) (h κ : ℝ) (star : Bool) (Z : Finset Blk) :
    charge (hσ := hσ) n h κ star Z (fun _ => 0) = 0 := by
  apply le_zero_iff.mp
  rw [← ENNReal.ofReal_zero, charge_le]
  intro φ _
  rw [zero_mul]
  exact (Bound.zero (n := n) (h := h) φ).jet

section Fields

variable {κ ε : ℝ} {star : Bool} {D : Cov} {g m : ℂ}
  {F₀ : Finset Blk → Blk → ℂ} {F₁ : ∀ (_ : Finset Blk) (l : Blk), Activity n σ hσ {l}}

def base (L : ℕ) (ε : ℝ) (D : Cov) (g m : ℂ) (i : Blk) (x : V) :=
  if hi : i ∈ Z then -coarsePotential L ε D g m (restrictField (singleton_subset_iff.mpr hi) x)
  else 0

def shift (F₀ : Finset Blk → Blk → ℂ)
    (F₁ : ∀ (_ : Finset Blk) (l : Blk), Activity n σ hσ {l}) (W : Finset Blk) (i : Blk) (x : V) :=
  if hi : i ∈ Z then F₀ W i + F₁ W i (restrictField (singleton_subset_iff.mpr hi) x) else 0

lemma coarse_smooth (hs : 4 ≤ σ) (i : Blk) :
    ContDiff ℝ n (fun y : Field σ hσ {i} => -coarsePotential L ε D g m y) := by
  unfold coarsePotential
  rw [PotentialEstimate.minus_potential]
  exact ContDiff.sum fun x _ => (PotentialEstimate.piece_formula (trace_bound_uniform hs)
    MeasurableSet.univ _ _ _ x n).1

lemma base_smooth (hs : 4 ≤ σ) (i : Blk) (hi : i ∈ Z) :
    ContDiff ℝ n (base (hσ := hσ) (Z := Z) L ε D g m i) := by
  unfold base
  simp only [dif_pos hi]
  let T : V →L[ℝ] Field σ hσ {i} := ⟨_, continuous_restrictField (singleton_subset_iff.mpr hi)⟩
  exact (coarse_smooth hs i).comp T.contDiff

lemma shift_smooth (W : Finset Blk) (i : Blk) :
    ContDiff ℝ n (shift (Z := Z) F₀ F₁ W i) := by
  unfold shift
  by_cases hi : i ∈ Z
  · simp only [dif_pos hi]
    let T : V →L[ℝ] Field σ hσ {i} := ⟨_, continuous_restrictField (singleton_subset_iff.mpr hi)⟩
    exact contDiff_const.add ((F₁ W i).smooth.comp T.contDiff)
  · simp only [dif_neg hi]
    exact contDiff_const

lemma make_disk (hs : 4 ≤ σ) (hL : 0 < L) (hh : 0 < h) (hk : 0 ≤ κ) (hR : 1 < R)
    (hZ : IsPoly L 1 Z) (φ : V) (hp : star = true → φ = 0)
    (H : ExtractionStable L ε R D g m F₀ (fun W l => (F₁ W l).toFun)
      (fun l => charge (hσ := hσ) n h κ star {l})) :
    Disk n h R φ (SmA L (nb Z)) (regBlock κ φ) (base L ε D g m) (shift F₀ F₁) := by
  refine ⟨hh, hR, fun i => zero_le_one.trans (regBlock_one hk φ i),
    fun _ hw => (mem_SmA.mp hw).2.2, base_smooth hs, shift_smooth, ?_⟩
  intro i hi z hz
  let S := SmA L (nb Z)
  let a := fun W => if W ∈ S then -z W else 0
  have ha (W) (_ : W ∈ sm L i) : ‖a W‖ ≤ 2 * R := by
    dsimp only [a]
    split
    next hW => rw [norm_neg]; exact hz W hW
    next => rw [norm_zero]; linarith
  have hN := (H i (hZ.2 i hi)).2 a ha
  rw [← ENNReal.ofReal_ofNat (n := 4), charge_le] at hN
  have ht := hN (restrictField (singleton_subset_iff.mpr hi) φ) (fun he => by
    rw [hp he, map_zero])
  rw [reg_restrict, prod_singleton] at ht
  have he (x : V) :
      (∑ W ∈ sm L i, a W * (F₀ W i + F₁ W i (restrictField (singleton_subset_iff.mpr hi) x))) =
      -∑ W ∈ S.filter (fun W => i ∈ W), z W * shift F₀ F₁ W i x := by
    simp only [a, ite_mul, zero_mul, neg_mul, ← sum_filter, sum_neg_distrib, S,
      sm_filter (i := 0) hL (nb_lev hZ.2), shift, dif_pos hi]
  let u := fun y : Field σ hσ {i} => Complex.exp (-coarsePotential L ε D g m y -
    ∑ W ∈ sm L i, a W * (F₀ W i + F₁ W i y))
  have hu : ContDiff ℝ n u :=
    ((coarse_smooth hs i).sub (ContDiff.sum fun W _ =>
      contDiff_const.mul (contDiff_const.add (F₁ W i).smooth))).cexp
  have hu' : Bound n h (restrictField (singleton_subset_iff.mpr hi) φ) u (4 * regBlock κ φ i) :=
    ⟨mul_nonneg (by norm_num) (zero_le_one.trans (regBlock_one hk φ i)), hu, ht⟩
  have hx := Bound.restrict (φ := φ) (singleton_subset_iff.mpr hi) hu'
  simp only [u, he, sub_neg_eq_add] at hx
  simpa only [base, dif_pos hi, S] using hx

end Fields

def jcost (L : ℕ) (S : Sets) (r : ℝ) :=
  nact (Tch L) id S (fun _ => True) (fun _ => r)

def cost (L : ℕ) (Λ : Finset Blk) (k : Finset Blk → ℝ) (r : ℝ) :=
  let S := SmA L Λ
  nact (Tch L) (Sum.elim id id) ((polys Λ).disjSum S) (Valid (Tch L))
    (Sum.elim (k + jcost L S r) (fun _ => r))

namespace Disk
variable {φ : Field σ hσ Z} {S T : Sets} {X : Finset Blk} {d : Blk → ℝ}
  {v : Blk → Field σ hσ Z → ℂ} {f : Finset Blk → Blk → Field σ hσ Z → ℂ}
  {K : Finset Blk → Field σ hσ Z → ℂ} {k : Finset Blk → ℝ}

def w (v : Blk → V → ℂ) (x : V) (i : Blk) := Complex.exp (v i x)
def pos (f : Finset Blk → Blk → V → ℂ) (x : V) (W : Finset Blk) (i : Blk) :=
  Complex.exp (f W i x)
def neg (f : Finset Blk → Blk → V → ℂ) (x : V) (W : Finset Blk) (i : Blk) :=
  Complex.exp (-f W i x)

theorem jp (L : ℕ) (H : Disk n h R φ S d v f) (hx : X ⊆ Z) :
    Bound n h φ (fun x => Extraction.wt (w v x) X * Jp (Tch L) (pos f x) S X)
      (jcost L S (rate n R) X * ∏ i ∈ X, d i) := by
  unfold Jp jcost nact Extraction.act
  simp only [mul_sum, sum_mul, if_true, prod_const]
  apply Bound.sum
  intro C hc
  have hu : U C = X := (mem_filter.mp hc).2
  have hs := mem_powerset.mp (mem_filter.mp (mem_filter.mp hc).1).1
  have hsub (W) (hw : W ∈ C) : X.filter (· ∈ W) = W := by
    ext i
    rw [mem_filter]
    exact and_iff_right_of_imp (fun hi => hu ▸ mem_U.mpr ⟨W,hw,hi⟩)
  have he (x : V) : (∏ W ∈ C, (Complex.exp (∑ i ∈ X.filter (· ∈ W), f W i x) - 1)) =
      ∏ W ∈ C, (Extraction.wt (pos f x W) W - 1) := by
    refine prod_congr rfl fun W hw => ?_
    rw [hsub W hw, Complex.exp_sum]
    rfl
  simpa only [zero_mul, one_mul, sum_const_zero, add_zero, he, Extraction.wt, w] using
    H.cross hs hx hu.symm.subset (b := 0) (e := 1) (by simp) (by simp)

theorem inverse (H : Disk n h R φ S d v f) (ht : T ⊆ S) (hx : X ⊆ Z) (hu : X ⊆ U T) :
    Bound n h φ (fun x => Extraction.wt (newW (w v x) (pos f x) S) X *
      ∏ W ∈ T, (Extraction.wt (neg f x W) (X.filter (· ∈ W)) - 1))
      (rate n R ^ T.card * ∏ i ∈ X, d i) := by
  simpa only [Extraction.wt, newW, w, pos, neg, one_mul, neg_one_mul, Complex.exp_add, Complex.exp_sum,
    ← sum_neg_distrib] using H.cross ht hx hu (b := 1) (e := -1) (by simp) (by simp)

theorem piece (hL : 0 < L) (H : Disk n h R φ S d v f)
    (hK : ∀ Y ⊆ Z, Bound n h φ (K Y) (k Y * ∏ i ∈ Y, d i)) {C : Family}
    (hc : C.toRight ⊆ S) (hz : supp (Sum.elim id id) C = Z) (hv : Valid (Tch L) C) :
    Bound n h φ (fun x => term (Tch L) (w v x) (fun Y => K Y x) (pos f x) (neg f x) S C)
      ((∏ a ∈ C, Sum.elim (k + jcost L S (rate n R)) (fun _ => rate n R) a) * ∏ i ∈ Z, d i) := by
  let Y := U C.toLeft
  have hy : Y ⊆ Z := by
    intro i hi
    obtain ⟨A,hA,hi⟩ := mem_U.mp hi
    rw [← hz]
    exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hA,hi⟩
  have hd : (↑C.toLeft : Set (Finset Blk)).PairwiseDisjoint id :=
    fun A hA B hB hn => apart_disjoint (tch_refl hL) (hv.1 A hA B hB hn)
  let kt := fun A x => Kt (Tch L) (w v x) (fun W => K W x) (pos f x) S A
  have hk (A) (hA : A ∈ C.toLeft) :
      Bound n h φ (kt A) ((k + jcost L S (rate n R)) A * ∏ i ∈ A, d i) := by
    have ha : A ⊆ Z := fun i hi => hy (mem_U.mpr ⟨A,hA,hi⟩)
    rw [Pi.add_apply, add_mul]
    exact (hK A ha).sub (H.jp L ha)
  have hl := Bound.prod H.hp.le C.toLeft hk
  have hu : Z \ Y ⊆ U C.toRight := by rw [← hz]; exact Step.supp_sdiff_subset C
  have hr := H.inverse hc sdiff_subset hu
  have he (W) (hw : W ∈ C.toRight) : (Z \ Y).filter (· ∈ W) = W \ Y := by
    have hs : W ⊆ Z := fun i hi => hz ▸ mem_biUnion.mpr ⟨_, mem_toRight.mp hw, hi⟩
    ext i
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
  have hh := hr.mul hl H.hp.le
  have hd' : (∏ A ∈ C.toLeft, ∏ i ∈ A, d i) = ∏ i ∈ Y, d i :=
    (show (∏ i ∈ Y, d i) = ∏ A ∈ C.toLeft, ∏ i ∈ A, d i from prod_biUnion hd).symm
  rw [prod_mul_distrib (s := C.toLeft), hd', mul_mul_mul_comm, prod_sdiff hy,
    mul_comm (rate n R ^ _)] at hh
  rw [Step.prod_sum_elim, prod_const]
  have eq (x : V) : (∏ W ∈ C.toRight, (Extraction.wt (neg f x W) ((Z \ Y).filter (· ∈ W)) - 1)) =
      ∏ W ∈ C.toRight, (Extraction.wt (neg f x W) (W \ Y) - 1) :=
    prod_congr rfl fun W hw => by rw [he W hw]
  simp only [eq] at hh
  simp only [term, if_pos hv, hz, mul_right_comm _ (∏ _ ∈ C.toLeft, _)]
  exact hh

theorem extracted {Λ : Finset Blk} (hL : 0 < L) (H : Disk n h R φ (SmA L Λ) d v f)
    (hK : ∀ Y ⊆ Z, Bound n h φ (K Y) (k Y * ∏ i ∈ Y, d i)) :
    Bound n h φ (fun x => extr (Tch L) Λ (w v x) (fun Y => K Y x) (pos f x) (neg f x)
      (SmA L Λ) Z) (cost L Λ k (rate n R) Z * ∏ i ∈ Z, d i) := by
  unfold extr cost nact Extraction.act
  rw [sum_mul]
  apply Bound.sum
  intro C hc
  by_cases hv : Valid (Tch L) C
  · rw [if_pos hv]
    exact H.piece hL hK (fun W hw => inr_mem_disjSum.mp
      (mem_powerset.mp (mem_filter.mp (mem_filter.mp hc).1).1 (mem_toRight.mp hw)))
      (mem_filter.mp hc).2 hv
  · simp only [term, if_neg hv, zero_mul]
    exact Bound.zero _

end Disk

section Pointwise

variable {κ ε : ℝ} {star : Bool} {D : Cov} {g m : ℂ}
  {F₀ : Finset Blk → Blk → ℂ} {F₁ : ∀ (_ : Finset Blk) (l : Blk), Activity n σ hσ {l}}
  {K : ∀ Y, Activity n σ hσ Y} {k : Finset Blk → ℝ}

lemma vacuum (hZ : IsPoly L 1 Z) (u : Blk → ℂ)
    (hu : ∀ i : Blk, i.lev = 1 → ‖u i‖ ≤ Real.log 2) :
    ‖(∏ i ∈ Z, Complex.exp (u i))⁻¹‖ ≤ (2 : ℝ) ^ Z.card := by
  rw [← prod_inv_distrib, norm_prod, ← prod_const]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => ?_
  rw [← Complex.exp_neg, Complex.norm_exp]
  exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
    (by rw [norm_neg]; exact hu i (hZ.2 i hi)))).trans_eq (Real.exp_log zero_lt_two)

lemma pointwise (hs : 4 ≤ σ) (hL : 0 < L) (hh : 0 < h) (hk : 0 ≤ κ) (hR : 1 < R)
    (H : ExtractionStable L ε R D g m F₀ (fun W l => (F₁ W l).toFun)
      (fun l => charge (hσ := hσ) n h κ star {l}))
    (hkn : ∀ Y, 0 ≤ k Y)
    (hK : ∀ Y, charge n h κ star Y (K Y) ≤ ENNReal.ofReal (k Y))
    (hZ : IsPoly L 1 Z) :
    charge n h κ star Z (extractionFor n L ε D g m K F₀ (fun W l => (F₁ W l).toFun) Z) ≤
      ENNReal.ofReal (2 ^ Z.card * cost L (nb Z) k (rate n R) Z) := by
  rw [charge_le]
  intro φ hp
  let U := fun (Y : Finset Blk) (x : V) => if hy : Y ⊆ Z then K Y (restrictField hy x) else 0
  have hU (Y) (hy : Y ⊆ Z) :
      Bound n h φ (U Y) (k Y * ∏ i ∈ Y, regBlock κ φ i) := by
    have he := charge_le.mp (hK Y) (restrictField hy φ) (fun he => by rw [hp he, map_zero])
    rw [reg_restrict] at he
    unfold U
    simp only [dif_pos hy]
    exact Bound.restrict hy ⟨mul_nonneg (hkn Y) (prod_nonneg fun i _ =>
      zero_le_one.trans (regBlock_one hk φ i)), (K Y).smooth, he⟩
  have he := (make_disk hs hL hh hk hR hZ φ hp H).extracted hL hU
  let u := fun i => ∑ W ∈ sm L i, F₀ W i
  have hv := vacuum hZ u (fun i hi => (H i hi).1)
  have ht := ((Bound.const φ _).mono hv).mul he hh.le
  have heq (x : V) : Disk.w (base L ε D g m) x =
      fun i => if hi : i ∈ Z then Complex.exp (-coarsePotential L ε D g m
        (restrictField (singleton_subset_iff.mpr hi) x)) else 1 := by
    funext i
    unfold Disk.w base
    split <;> simp
  have hg : largeReg κ φ = ∏ i ∈ Z, regBlock κ φ i := reg_restrict κ φ (Subset.refl Z)
  rw [hg, mul_assoc]
  unfold extractionFor
  simp only [if_pos hZ]
  simpa only [heq] using! ht.jet

end Pointwise

/-! 两次求和只需在任意有限的同层区域中完成。 -/

attribute [local irreducible] Dg

section Sums

variable {Λ Γ : Finset Blk} {r b m : ℝ} {k : Finset Blk → ℝ}

/-- 两个数值归并中，出现的对象均包含在支集之并内。 -/
lemma cost_local (h : Z ⊆ Λ) (h' : Z ⊆ Γ) :
    cost L Λ k r Z = cost L Γ k r Z := by
  have hs (W) (hw : W ⊆ Z) : W ∈ SmA L Λ ↔ W ∈ SmA L Γ := by
    simp only [mem_SmA, hw.trans h, hw.trans h', true_and]
  have hj (Y) (hy : Y ⊆ Z) : jcost L (SmA L Λ) r Y = jcost L (SmA L Γ) r Y := by
    refine Step.act_local ?_ (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    exact fun W => and_congr_left fun hw => hs W (hw.trans hy)
  refine Step.act_local ?_ (fun _ _ _ => rfl) ?_
  · rintro (Y|W)
    · simp only [inl_mem_disjSum, mem_polys, Sum.elim_inl, id_eq]
      exact ⟨fun a => ⟨⟨a.2.trans h',a.1.2⟩,a.2⟩, fun a => ⟨⟨a.2.trans h,a.1.2⟩,a.2⟩⟩
    · simp only [inr_mem_disjSum, Sum.elim_inr, id_eq]
      exact and_congr_left (hs W)
  · intro C _ _ hc _
    split
    · refine prod_congr rfl ?_
      rintro (Y|W) ha
      · simp only [Sum.elim_inl, Pi.add_apply, hj Y (hc _ ha)]
      · rfl
    · rfl

def root (Λ : Finset Blk) (b : ℝ) (k : Finset Blk → ℝ) (x : Blk) :=
  ∑ X ∈ Λ.powerset.filter (fun Y => x ∈ Y), b ^ X.card * k X

def incident {ι : Type} (S : Finset ι) (s : ι → Finset Blk) (b : ℝ) (w : ι → ℝ) (x : Blk) :=
  ∑ a ∈ S.filter (fun a => x ∈ s a), b ^ (s a).card * w a

lemma exp_one : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one

lemma tree {ι : Type} [DecidableEq ι] {s : ι → Finset Blk} {S : Finset ι} {w : ι → ℝ}
    (Vld : Finset ι → Prop) (hL : 0 < L) (hΛ : ∀ i ∈ Λ, i.lev = 1)
    (hs : ∀ a ∈ S, s a ⊆ Λ) (hb : 1 ≤ b) (hw : ∀ a, 0 ≤ w a) (hm : 0 ≤ m)
    (hinc : ∀ i ∈ Λ, incident S s (b * Real.exp 1) w i ≤ m) (ht : 27 * m ≤ 1)
    (x : Blk) (hx : x ∈ Λ) : root Λ b (nact (Tch L) s S Vld w) x ≤ m := by
  have he (i) (hi : i ∈ Λ) :
      (∑ a ∈ S.filter (fun a => i ∈ s a),
        gw (fun _ => b) (s a) * w a * Real.exp ((s a \ ∅).card)) ≤ m := by
    simp only [gw, prod_const, sdiff_empty]
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) (hinc i hi)
    rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_right_comm]
  have hh := sum_gw_nact_le (Λ := Λ) (Fz := ∅) (T := Tch L) (s := s) (S := S)
    («V» := Vld) (γ := fun _ => b) (fun _ _ => tch_symm) hs
    (fun _ _ _ a _ a' _ hn ht' => by
      unfold link
      simp only [sdiff_empty]
      unfold tch Apart at ht'
      push Not at ht'
      exact ht'.resolve_left hn)
    (fun _ => hb) hw hm (by norm_num : (0 : ℝ) ≤ 27)
    (fun i hi => he i (mem_sdiff.mp hi).1) (fun i hi => by
      rw [sdiff_empty] at hi ⊢
      exact_mod_cast uniform_degree hL hΛ i hi) ht x
  simpa only [gw, prod_const, root] using hh.trans (he x hx)

def smallCost (L : ℕ) (b r : ℝ) := (Dg L : ℝ) * ((b * 2 * Real.exp 1 * Real.exp 1) ^ 8 * r)

lemma small_incident (hL : 0 < L) (hΛ : ∀ i ∈ Λ, i.lev = 1) (hb : 1 ≤ b) (hr : 0 ≤ r)
    (x : Blk) : incident (SmA L Λ) id b (fun _ => r) x ≤ (Dg L : ℝ) * (b ^ 8 * r) := by
  unfold incident
  refine (sum_le_sum fun W hw => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb
    (mem_SmA.mp (mem_filter.mp hw).1).2.2) hr).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_SmA_le hL hΛ x)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) hr)

lemma cost_nn (hk : ∀ Y, 0 ≤ k Y) (hr : 0 ≤ r) (L : ℕ) (Λ Z : Finset Blk) :
    0 ≤ cost L Λ k r Z := by
  apply nact_nonneg
  rintro (Y|W)
  · exact add_nonneg (hk Y) (nact_nonneg (fun _ => hr) _)
  · exact hr

theorem finite_sum (hL : 0 < L) (hΛ : ∀ i ∈ Λ, i.lev = 1) (hb : 1 ≤ b) (hr : 0 ≤ r)
    (hk : ∀ Y, 0 ≤ k Y) (hm : 0 ≤ m)
    (hroot : ∀ i ∈ Λ, root Λ (b * 2 * Real.exp 1) k i ≤ m)
    (ht : 27 * (m + 2 * smallCost L b r) ≤ 1) (x : Blk) (hx : x ∈ Λ) :
    root Λ (b * 2) (cost L Λ k r) x ≤ m + 2 * smallCost L b r := by
  let S := SmA L Λ
  let u := b * 2 * Real.exp 1
  have h₂ := one_le_mul_of_one_le_of_one_le hb (one_le_two (α := ℝ))
  have hu : 1 ≤ u := one_le_mul_of_one_le_of_one_le h₂ exp_one
  have hs : 0 ≤ smallCost L b r := by unfold smallCost; positivity
  have hj (i) (hi : i ∈ Λ) : root Λ u (jcost L S r) i ≤ smallCost L b r :=
    tree _ hL hΛ (fun _ hw => (mem_SmA.mp hw).1) hu (fun _ => hr) hs
      (fun i _ => small_incident hL hΛ (one_le_mul_of_one_le_of_one_le hu exp_one) hr i)
      (by linarith) i hi
  have hw : ∀ a : Finset Blk ⊕ Finset Blk,
      0 ≤ Sum.elim (k + jcost L S r) (fun _ => r) a := by
    rintro (Y|W)
    · exact add_nonneg (hk Y) (nact_nonneg (fun _ => hr) _)
    · exact hr
  refine tree _ hL hΛ ?_ h₂ hw (by positivity) ?_ ht x hx
  · rintro (Y|W) ha
    · exact (mem_polys.mp (inl_mem_disjSum.mp ha)).1
    · exact (mem_SmA.mp (inr_mem_disjSum.mp ha)).1
  intro i hi
  have hleft : incident (polys Λ) id u (k + jcost L S r) i ≤ m + smallCost L b r := by
    refine le_trans (b := root Λ u (k + jcost L S r) i) ?_ ?_
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
        (fun Y _ _ => mul_nonneg (pow_nonneg (zero_le_one.trans hu) _) (hw (.inl Y)))
    · simp only [root, Pi.add_apply, mul_add, sum_add_distrib]
      exact add_le_add (hroot i hi) (hj i hi)
  have hright : incident S id u (fun _ => r) i ≤ smallCost L b r :=
    (small_incident hL hΛ hu hr i).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hu)
        (le_mul_of_one_le_right (zero_le_one.trans hu) exp_one) _) hr) (Nat.cast_nonneg _))
  unfold incident
  rw [Step.sum_disjSum_filter]
  exact (add_le_add hleft hright).trans_eq (by ring)

end Sums

section Global

def unit (L : ℕ) (p : ℝ) := (2 : ℝ) ^ p * (L : ℝ) ^ 5

lemma weight (L : ℕ) (p : ℝ) (Y : Finset Blk) :
    polymerWeight L p Y = ENNReal.ofReal (unit L p ^ Y.card) := by
  rw [polymerWeight, unit, mul_pow, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), pow_mul]

variable {p r : ℝ} {N f : Finset Blk → ℝ≥0∞}

lemma spare (hp : 1 ≤ unit L p) : unit L p * 2 * Real.exp 1 ≤ unit L (p + 4) := by
  have he : unit L (p+4) = unit L p * 16 := by
    unfold unit
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
    ring
  rw [he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_three]) (zero_le_one.trans hp)

lemma input_finite (hp : 1 ≤ unit L p) (hs : ∀ Y, ¬ IsPoly L 1 Y → N Y = 0)
    (ht : polymerNorm L 1 (p + 4) N ≠ ⊤) (Y : Finset Blk) : N Y ≠ ⊤ := by
  by_cases hy : IsPoly L 1 Y
  swap
  · rw [hs Y hy]
    exact ENNReal.zero_ne_top
  obtain ⟨x,hx⟩ := hy.1.1
  have h1 := (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp
    (one_le_two (α := ℝ))) exp_one).trans (spare hp)
  have hw : 1 ≤ polymerWeight L (p + 4) Y := by
    rw [weight]
    exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ h1)
  let I := {W : Finset Blk // IsPoly L 1 W ∧ x ∈ W}
  refine ne_top_of_le_ne_top ht ((le_mul_of_one_le_left zero_le hw).trans ?_)
  refine (ENNReal.le_tsum (f := fun W : I => polymerWeight L (p+4) W.val * N W.val)
    ⟨Y,hy,hx⟩).trans ?_
  exact le_iSup (fun i : {i : Blk // i.lev = 1} =>
    ∑' W : {W : Finset Blk // IsPoly L 1 W ∧ i.val ∈ W}, polymerWeight L (p+4) W.val * N W.val)
      ⟨x,hy.2 x hx⟩

lemma input_root (hp : 1 ≤ unit L p) (hs : ∀ Y, ¬ IsPoly L 1 Y → N Y = 0)
    (ht : polymerNorm L 1 (p + 4) N ≠ ⊤) (Λ : Finset Blk) (x : Blk) (hx : x.lev = 1) :
    root Λ (unit L p * 2 * Real.exp 1) (fun Y => (N Y).toReal) x ≤
      (polymerNorm L 1 (p + 4) N).toReal := by
  let I := {W : Finset Blk // IsPoly L 1 W ∧ x ∈ W}
  let w := fun W : I => polymerWeight L (p+4) W.val * N W.val
  let S := (Λ.powerset.filter (fun Y => x ∈ Y)).filter (IsPoly L 1)
  let g : S → I := fun Y =>
    ⟨Y.val, (mem_filter.mp Y.property).2, (mem_filter.mp (mem_filter.mp Y.property).1).2⟩
  have hg : Function.Injective g := fun _ _ he => Subtype.ext (congrArg (fun Y : I => Y.val) he)
  have hu : ∑' Y : I, w Y ≤ polymerNorm L 1 (p+4) N :=
    le_iSup (fun i : {i : Blk // i.lev = 1} =>
      ∑' Y : {Y : Finset Blk // IsPoly L 1 Y ∧ i.val ∈ Y}, polymerWeight L (p+4) Y.val * N Y.val)
        ⟨x,hx⟩
  have hsum := (ENNReal.sum_le_tsum (f := w) (S.attach.image g)).trans hu
  rw [sum_image (fun _ _ _ _ he => hg he)] at hsum
  have hb := zero_le_one.trans hp
  apply (ENNReal.ofReal_le_iff_le_toReal ht).mp
  unfold root
  rw [← sum_filter_of_ne (p := IsPoly L 1) (fun Y _ hn => by
    by_contra h
    simp [hs Y h] at hn), ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine le_trans ?_ hsum
  rw [← sum_attach]
  refine sum_le_sum fun Y _ => ?_
  change ENNReal.ofReal (_ * (N Y.val).toReal) ≤ polymerWeight L (p+4) Y.val * N Y.val
  rw [weight, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (input_finite hp hs ht Y.val)]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (spare hp) _)) zero_le

/-- 对每个根和每个有限部分和，取区域为根与所有支集的并，再取上确界。 -/
theorem global_sum (hL : 0 < L) (hp : 1 ≤ unit L p) (hr : 0 ≤ r)
    (hs : ∀ Y, ¬ IsPoly L 1 Y → N Y = 0) (ht : polymerNorm L 1 (p + 4) N ≠ ⊤)
    (hsmall : 27 * ((polymerNorm L 1 (p + 4) N).toReal + 2 * smallCost L (unit L p) r) ≤ 1)
    (hf : ∀ Z, IsPoly L 1 Z → f Z ≤
      ENNReal.ofReal (2 ^ Z.card * cost L (nb Z) (fun Y => (N Y).toReal) r Z)) :
    polymerNorm L 1 p f ≤ ENNReal.ofReal
      ((polymerNorm L 1 (p + 4) N).toReal + 2 * smallCost L (unit L p) r) := by
  let k := fun Y => (N Y).toReal
  have hk (Y) : 0 ≤ k Y := ENNReal.toReal_nonneg
  have hb := zero_le_one.trans hp
  refine iSup_le fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let Λ := insert x.val (S.biUnion Subtype.val)
  have hx : x.val ∈ Λ := mem_insert_self ..
  have hΛ (i) (hi : i ∈ Λ) : i.lev = 1 := by
    rcases mem_insert.mp hi with rfl | hi
    · exact x.property
    obtain ⟨Y,_,hi⟩ := mem_biUnion.mp hi
    exact Y.property.1.2 i hi
  have hsub (Y) (hY : Y ∈ S) : Y.val ⊆ Λ :=
    fun _ hi => mem_insert_of_mem (mem_biUnion.mpr ⟨Y,hY,hi⟩)
  have h := finite_sum hL hΛ hp hr hk ENNReal.toReal_nonneg
    (fun i hi => input_root hp hs ht Λ i (hΛ i hi)) hsmall x.val hx
  have hin : S.image Subtype.val ⊆ Λ.powerset.filter (fun Y => x.val ∈ Y) := by
    intro Y hY
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hY
    exact mem_filter.mpr ⟨mem_powerset.mpr (hsub W hW),W.property.2⟩
  have hn (Y : Finset Blk) : 0 ≤ (unit L p * 2) ^ Y.card * cost L Λ k r Y :=
    mul_nonneg (by positivity) (cost_nn hk hr _ _ _)
  have he := ENNReal.ofReal_le_ofReal
    ((sum_le_sum_of_subset_of_nonneg hin (fun Y _ _ => hn Y)).trans h)
  rw [ENNReal.ofReal_sum_of_nonneg (fun Y _ => hn Y),
    sum_image (fun _ _ _ _ h => Subtype.ext h)] at he
  refine le_trans (sum_le_sum fun Y hY => ?_) he
  refine (mul_le_mul_of_nonneg_left (hf Y.val Y.property.1) zero_le).trans_eq ?_
  rw [weight, ← ENNReal.ofReal_mul (by positivity), cost_local (self_nb _) (hsub Y hY),
    mul_pow, mul_assoc]

end Global

def fee (n L : ℕ) (p : ℝ) := 1 + 2 * smallCost L (unit L p) (rate n 1)

lemma fee_pos (n L : ℕ) (p : ℝ) : 0 < fee n L p := by
  unfold fee smallCost rate
  positivity

lemma fee_bound {p : ℝ} (hR : 1 < R) :
    2 * smallCost L (unit L p) (rate n R) ≤ fee n L p / R := by
  have hp := zero_lt_one.trans hR
  unfold fee smallCost rate
  rw [div_one]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hp.le)
  ring

theorem estimate {p κ ε : ℝ} {star : Bool} {D : Cov} {g m : ℂ}
    {F₀ : Finset Blk → Blk → ℂ} {F₁ : ∀ (_ : Finset Blk) (l : Blk), Activity n σ hσ {l}}
    {K : ∀ Y, Activity n σ hσ Y}
    (hs : 4 ≤ σ) (hL : 0 < L) (hp : 1 ≤ unit L p) (hh : 0 < h) (hk : 0 ≤ κ)
    (hR : 3 + 54 * fee n L p ≤ R) (hsupp : SupportedOnPolymers L 1 (fun Y => K Y))
    (H : ExtractionStable L ε R D g m F₀ (fun W l => (F₁ W l).toFun)
      (fun l => charge (hσ := hσ) n h κ star {l}))
    (ht : polymerNorm L 1 (p + 4) (fun Y => charge n h κ star Y (K Y)) ≤
      ENNReal.ofReal (1 / 54)) :
    polymerNorm L 1 p (fun Z => charge n h κ star Z
      (extractionFor n L ε D g m K F₀ (fun W l => (F₁ W l).toFun) Z)) ≤
      polymerNorm L 1 (p + 4) (fun Y => charge n h κ star Y (K Y)) +
        ENNReal.ofReal (fee n L p / R) := by
  let N := fun Y => charge n h κ star Y (K Y)
  let t := polymerNorm L 1 (p+4) N
  have ht' : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have hm : t.toReal ≤ 1 / 54 := ENNReal.toReal_le_of_le_ofReal (by norm_num) ht
  have hN (Y) (hy : ¬ IsPoly L 1 Y) : N Y = 0 := by
    unfold N
    rw [show (K Y).toFun = fun _ => 0 from funext (hsupp Y hy)]
    exact charge_zero _ _ _ _ _
  have hfee := fee_pos n L p
  have hr : 1 < R := by linarith
  have hR' : fee n L p / R ≤ 1 / 54 :=
    (div_le_iff₀ (zero_lt_one.trans hr)).mpr (by linarith)
  have hf := fee_bound (n := n) (L := L) (p := p) hr
  have hsmall : 27 * (t.toReal + 2 * smallCost L (unit L p) (rate n R)) ≤ 1 := by
    linarith only [hm, hR', hf]
  refine le_trans (global_sum hL hp (rate_nn n hr) hN ht' hsmall ?_) ?_
  · intro Z hZ
    exact pointwise hs hL hh hk hr H (fun _ => ENNReal.toReal_nonneg)
      (fun Y => (ENNReal.ofReal_toReal (input_finite hp hN ht' Y)).symm.le) hZ
  · refine (ENNReal.ofReal_le_ofReal (add_le_add (le_refl t.toReal) hf)).trans_eq ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
      (div_nonneg hfee.le (zero_lt_one.trans hr).le), ENNReal.ofReal_toReal ht']

end Extract

open Extract

/-- B11。两个范数共用同一小量阈值和抽取半径；整体常数可取一。 -/
theorem extraction_uniform (n : ℕ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ p : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ), Odd L → L₀ ≤ L →
    ∃ Cₗ : ℝ, 0 < Cₗ ∧ ∃ extractSmall : ℝ, 0 < extractSmall ∧
    ∃ extractRadius : ℝ, 2 < extractRadius ∧
    ∀ {K₁ A κ c ε gbar : ℝ} {σ : ℕ} (hσ : 2 ≤ σ), 4 ≤ σ → 0 < κ → 0 < c → 0 < gbar →
    ∀ D : CovarianceData K₁ σ L ε,
    ∀ g m, InCouplingRange A gbar (1 / 6) g m →
    ∀ (K : ∀ X, Activity n σ hσ X) (F₀ : Finset Blk → Blk → ℂ)
      (F₁ : ∀ (_W : Finset Blk) (l : Blk), Activity n σ hσ {l}) (R : ℝ),
      SupportedOnPolymers L 1 (fun X => K X) →
      extractRadius ≤ R →
    let h := activityRadius c gbar
    let hstar := referenceRadius L ε
    let f := fun W l φ => (F₁ W l) φ
    let E := extractionFor n L ε D.cov g m K F₀ f
    let t := globalFieldNorm n L 1 (p + 4) h κ (fun X => K X)
    let tstar := globalZeroNorm n L 1 (p + 4) hstar (fun X => K X)
    (ExtractionStable L ε R D.cov g m F₀ f (fun _ => fieldNorm n h κ) →
      t ≤ ENNReal.ofReal extractSmall →
      globalFieldNorm n L 1 p h κ E ≤ ENNReal.ofReal K₀ * (t + ENNReal.ofReal (Cₗ / R))) ∧
    (ExtractionStable L ε R D.cov g m F₀ f (fun _ => zeroFieldNorm n hstar) →
      tstar ≤ ENNReal.ofReal extractSmall →
      globalZeroNorm n L 1 p hstar E ≤ ENNReal.ofReal K₀ * (tstar + ENNReal.ofReal (Cₗ / R))) := by
  refine ⟨1, one_pos, fun p => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 : ℝ) ^ p)⁻¹
  refine ⟨max 3 N, le_max_left _ _, fun L ho hL => ?_⟩
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast ho.pos
  have hp : 1 ≤ Extract.unit L p := by
    have h : ((2 : ℝ) ^ p)⁻¹ ≤ (L : ℝ) :=
      hN.trans (by exact_mod_cast (max_le_iff.mp hL).2)
    unfold Extract.unit
    rw [mul_comm, ← inv_le_iff_one_le_mul₀ (by positivity)]
    exact h.trans (le_self_pow₀ hl (by decide : (5 : ℕ) ≠ 0))
  have hf := fee_pos n L p
  refine ⟨fee n L p, hf, 1 / 54, by norm_num, 3 + 54 * fee n L p, by linarith, ?_⟩
  intro K₁ A κ c ε gbar σ hσ hs hk hc hg D g m _ K F₀ F₁ R hK hR h hstar f E t tstar
  have hh : 0 < h := by unfold h activityRadius; positivity
  have hh' : 0 < hstar := Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) _
  rw [ENNReal.ofReal_one, one_mul, one_mul]
  exact ⟨fun H ht => estimate (F₁ := F₁) (K := K) (star := false) hs ho.pos hp hh hk.le hR hK H ht,
    fun H ht => estimate (F₁ := F₁) (K := K) (star := true) hs ho.pos hp hh' hk.le hR hK H ht⟩

end
end ConformalPhi4.BMS.Order
