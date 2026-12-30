import ConformalQFT.MeshStep
import ConformalPhi4.BMS.Extraction

/-! Extraction at a fixed derivative radius. The exponential on one
block uses the mesh potential. Only the restriction of the regulator
and the two sums over connected families involve the geometry of the
ambient Sobolev space. -/
namespace ConformalQFT.Lattice.Mesh.Counterterm
open Finset MeasureTheory ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Extract Extraction Polymer ActBound
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
attribute [local irreducible] Dg

variable {σ n L M : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk}
    {p h κ R c : ℝ} {star : Bool} {g m : ℂ}
    {K : ∀ Y : Finset Blk, BMS.Field σ hσ Y → ℂ}
    {F : ∀ (_ : Finset Blk) (l : Blk), BMS.Field σ hσ {l} → ℂ}
    {E : Blk → ℂ}
local notation "V" => BMS.Field σ hσ Z

def base (M : ℕ) (g m : ℂ) (c : ℝ) (l : Blk) (φ : V) :=
  if hl : l ∈ Z then
    -meshPotential M ∅ g m c (restrictField (singleton_subset_iff.mpr hl) φ)
  else 0

def shift (F : ∀ (_ : Finset Blk) (l : Blk), BMS.Field σ hσ {l} → ℂ)
    (W : Finset Blk) (l : Blk) (φ : V) :=
  if hl : l ∈ Z then F W l (restrictField (singleton_subset_iff.mpr hl) φ) else 0

def applyStep (M L : ℕ) (g m : ℂ) (c : ℝ)
    (K : ∀ Y : Finset Blk, BMS.Field σ hσ Y → ℂ)
    (F : ∀ (_ : Finset Blk) (l : Blk), BMS.Field σ hσ {l} → ℂ)
    (E : Blk → ℂ) (Z : Finset Blk) (φ : BMS.Field σ hσ Z) :=
  if IsPoly L 1 Z then
    extractStep L (nb Z) (Disk.w (base M g m c) φ)
      (fun Y => if hy : Y ⊆ Z then K Y (restrictField hy φ) else 0)
      (fun W l => shift F W l φ) E Z
  else 0

def Stable (n M L : ℕ) (star : Bool) (h κ R : ℝ) (g m : ℂ) (c : ℝ)
    (F : ∀ (_ : Finset Blk) (l : Blk), BMS.Field σ hσ {l} → ℂ) :=
  ∀ i : Blk, i.lev = 1 → ∀ z : Finset Blk → ℂ, (∀ W ∈ sm L i, ‖z W‖ ≤ 2*R) →
    charge n h κ star {i} (fun φ => Complex.exp
      (-meshPotential M ∅ g m c φ + ∑ W ∈ sm L i, z W * F W i φ)) ≤ ENNReal.ofReal 4

lemma base_smooth (hM : Odd M) (hs : 4 ≤ σ) (i : Blk) (hi : i ∈ Z) :
    ContDiff ℝ n (base (hσ := hσ) (Z := Z) M g m c i) := by
  unfold base
  simp only [dif_pos hi]
  let T : V →L[ℝ] BMS.Field σ hσ {i} := ⟨_, continuous_restrictField (singleton_subset_iff.mpr hi)⟩
  exact (contDiff_infty.mp (potential_smooth hM hs ∅ g m c) n).neg.comp T.contDiff

lemma shift_smooth (hf : ∀ W i, ContDiff ℝ n (F W i)) (W : Finset Blk) (i : Blk) :
    ContDiff ℝ n (shift (Z := Z) F W i) := by
  unfold shift
  by_cases hi : i ∈ Z
  · simp only [dif_pos hi]
    let T : V →L[ℝ] BMS.Field σ hσ {i} := ⟨_,continuous_restrictField (singleton_subset_iff.mpr hi)⟩
    exact (hf W i).comp T.contDiff
  · simp only [dif_neg hi]
    exact contDiff_const

lemma disk (hM : Odd M) (hs : 4 ≤ σ) (hL : 0 < L) (hh : 0 < h) (hk : 0 ≤ κ)
    (hR : 1 < R) (hz : IsPoly L 1 Z) (φ : V) (hp : star = true → φ = 0)
    (hf : ∀ W i, ContDiff ℝ n (F W i)) (H : Stable n M L star h κ R g m c F) :
    Disk n h R φ (SmA L (nb Z)) (regBlock κ φ) (base M g m c) (shift F) := by
  refine ⟨hh,hR,fun i => zero_le_one.trans (regBlock_one hk φ i),
    fun _ hw => (mem_SmA.mp hw).2.2,base_smooth hM hs,shift_smooth hf,?_⟩
  intro i hi z hz'
  let S := SmA L (nb Z)
  let a := fun W => if W ∈ S then z W else 0
  have ha (W) (_ : W ∈ sm L i) : ‖a W‖ ≤ 2*R := by
    unfold a
    split
    · exact hz' W ‹_›
    · rw [norm_zero]; linarith
  have ht := charge_le.mp (H i (hz.2 i hi) a ha) (restrictField (singleton_subset_iff.mpr hi) φ)
    (fun he => by rw [hp he,map_zero])
  rw [reg_restrict,prod_singleton] at ht
  have he (x : V) : (∑ W ∈ sm L i, a W * F W i (restrictField (singleton_subset_iff.mpr hi) x)) =
      ∑ W ∈ S.filter (fun W => i ∈ W), z W * shift F W i x := by
    simp only [a,ite_mul,zero_mul,← sum_filter,S,sm_filter (i := 0) hL (nb_lev hz.2),shift,dif_pos hi]
  let u := fun y : BMS.Field σ hσ {i} => Complex.exp
    (-meshPotential M ∅ g m c y + ∑ W ∈ sm L i, a W * F W i y)
  have hu : ContDiff ℝ n u :=
    ((contDiff_infty.mp (potential_smooth hM hs ∅ g m c) n).neg.add
      (ContDiff.sum fun W _ => contDiff_const.mul (hf W i))).cexp
  have hv : Bound n h (restrictField (singleton_subset_iff.mpr hi) φ) u (4*regBlock κ φ i) :=
    ⟨mul_nonneg (by norm_num) (zero_le_one.trans (regBlock_one hk φ i)),hu,ht⟩
  have hx := Bound.restrict (φ := φ) (singleton_subset_iff.mpr hi) hv
  simpa only [u,he,base,dif_pos hi,S] using hx

lemma pointwise (hM : Odd M) (hs : 4 ≤ σ) (hL : 0 < L) (hh : 0 < h) (hk : 0 ≤ κ)
    (hR : 1 < R) (hf : ∀ W i, ContDiff ℝ n (F W i)) (H : Stable n M L star h κ R g m c F)
    (he : ∀ i : Blk, i.lev = 1 → ‖E i‖ ≤ Real.log 2)
    (hK : ∀ Y, ContDiff ℝ n (K Y)) {k : Finset Blk → ℝ} (hkn : ∀ Y, 0 ≤ k Y)
    (hb : ∀ Y, charge n h κ star Y (K Y) ≤ ENNReal.ofReal (k Y)) (hz : IsPoly L 1 Z) :
    charge n h κ star Z (applyStep M L g m c K F E Z) ≤
      ENNReal.ofReal (2 ^ Z.card * cost L (nb Z) k (rate n R) Z) := by
  rw [charge_le]
  intro φ hp
  let U := fun (Y : Finset Blk) (x : V) => if hy : Y ⊆ Z then K Y (restrictField hy x) else 0
  have hU (Y) (hy : Y ⊆ Z) : Bound n h φ (U Y) (k Y * ∏ i ∈ Y, regBlock κ φ i) := by
    have h := charge_le.mp (hb Y) (restrictField hy φ) (fun e => by rw [hp e,map_zero])
    rw [reg_restrict] at h
    unfold U
    simp only [dif_pos hy]
    exact Bound.restrict hy ⟨mul_nonneg (hkn Y) (prod_nonneg fun i _ =>
      zero_le_one.trans (regBlock_one hk φ i)),hK Y,h⟩
  have hv := (disk hM hs hL hh hk hR hz φ hp hf H).extracted hL hU
  have ht := ((Bound.const φ _).mono (vacuum hz E he)).mul hv hh.le
  have hg : largeReg κ φ = ∏ i ∈ Z, regBlock κ φ i := reg_restrict κ φ (Subset.refl Z)
  rw [hg,mul_assoc]
  unfold applyStep
  simp only [if_pos hz,extractStep]
  exact ht.jet

theorem estimate (hM : Odd M) (hs : 4 ≤ σ) (hL : 0 < L) (hp : 1 ≤ unit L p)
    (hh : 0 < h) (hk : 0 ≤ κ) (hR : 3 + 54*fee n L p ≤ R)
    (hf : ∀ W i, ContDiff ℝ n (F W i)) (H : Stable n M L star h κ R g m c F)
    (he : ∀ i : Blk, i.lev = 1 → ‖E i‖ ≤ Real.log 2)
    (hK : ∀ Y, ContDiff ℝ n (K Y)) (hsupp : SupportedOnPolymers L 1 K)
    (ht : polymerNorm L 1 (p+4) (fun Y => charge n h κ star Y (K Y)) ≤ ENNReal.ofReal (1/54)) :
    polymerNorm L 1 p (fun Z => charge n h κ star Z (applyStep M L g m c K F E Z)) ≤
      polymerNorm L 1 (p+4) (fun Y => charge n h κ star Y (K Y)) + ENNReal.ofReal (fee n L p / R) := by
  let N := fun Y => charge n h κ star Y (K Y)
  let t := polymerNorm L 1 (p+4) N
  have ht' : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have hm : t.toReal ≤ 1/54 := ENNReal.toReal_le_of_le_ofReal (by norm_num) ht
  have hN (Y) (hy : ¬ IsPoly L 1 Y) : N Y = 0 := by
    unfold N
    rw [show K Y = fun _ => 0 from funext (hsupp Y hy)]
    exact charge_zero _ _ _ _ _
  have hfee := fee_pos n L p
  have hr : 1 < R := by linarith
  have hR' : fee n L p / R ≤ 1/54 := (div_le_iff₀ (zero_lt_one.trans hr)).mpr (by linarith)
  have hb := fee_bound (n := n) (L := L) (p := p) hr
  have hsmall : 27 * (t.toReal + 2*smallCost L (unit L p) (rate n R)) ≤ 1 := by
    linarith only [hm,hR',hb]
  refine le_trans (global_sum hL hp (rate_nn n hr) hN ht' hsmall ?_) ?_
  · exact fun _ hz => pointwise hM hs hL hh hk hr hf H he hK (fun _ => ENNReal.toReal_nonneg)
      (fun Y => (ENNReal.ofReal_toReal (input_finite hp hN ht' Y)).symm.le) hz
  · refine (ENNReal.ofReal_le_ofReal (add_le_add (le_refl t.toReal) hb)).trans_eq ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (div_nonneg hfee.le (zero_lt_one.trans hr).le),
      ENNReal.ofReal_toReal ht']

end
end ConformalQFT.Lattice.Mesh.Counterterm
