import ConformalPhi4.Point.TorusBall
import ConformalPhi4.Point.SliceAffine
import ConformalPhi4.Point.Polarization

/-! 任意阶合并标记在环面上的一致范数。先把所有标签同时压到
B9/B11 小球中，再利用各根方向的精确仿射性还原系数。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical JetN Point.Labels
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m b κ : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a]
  {ι : Type} [DecidableEq ι] {s : Finset ι}

lemma NormBound.coefficient {f : Finset ι → Activities a}
    (h : ∀ t ⊆ s, NormBound A κ (f t) b) :
    NormBound A κ (Point.Labels.coeff f s) (2^s.card * b) := by
  have he : Point.Labels.coeff f s = ∑ t ∈ s.powerset, ((-1:ℂ)^(s \ t).card) • f t := by
    unfold Point.Labels.coeff
    refine sum_congr rfl fun t _ => ?_
    funext X φ
    simp [zsmul_eq_mul]
  have hh := NormBound.sum (A := A) (s := s.powerset) (fun t ht =>
    (h t (mem_powerset.mp ht)).scale ((-1:ℂ)^(s \ t).card))
  rw [he]
  simpa only [norm_pow,norm_neg,norm_one,one_pow,one_mul,sum_const,nsmul_eq_mul,card_powerset,
    Nat.cast_pow,Nat.cast_ofNat] using hh

variable [NeZero P.L]
  {w : ι → Activities (a*P.L)} (room : MarkRoom A) (ha : 29 ≤ a) (he : P.A*ε ≤ P.cL)
  (h : A.Critical g m) (n : ℕ) {c : ι → ℝ}
  (hw : ∀ i ∈ s, NormBound A (2*P.κ) (w i) (c i))
  (hx : ∀ i ∈ s, ∃ x, At x (w i))

lemma group_eq (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (w : ι → Activities (a*P.L)) (s : Finset ι) :
    torusGroup a A g m n w s =
      Point.Labels.mixed (torusStep a A g m n) (torusK A g m n (a*P.L)) w s := by
  funext X φ
  simp only [torusGroup,Point.Labels.mixed,Point.Labels.coeff,Finset.sum_apply,Pi.smul_apply]
  refine sum_congr rfl fun t _ => ?_
  have heq : corners (noiseK a A g m n φ) (fun i => inNoise (L := P.L) ε φ (w i)) t =
      inNoise (L := P.L) ε φ (corners (torusK A g m n (a*P.L)) w t) := by
    funext Y ζ
    simp only [corners,noiseK,inNoise,Pi.add_apply,Finset.sum_apply]
  rw [heq]; rfl

include room ha h in
lemma torus_line {K v : Activities (a*P.L)} (hK : Controlled (2*P.κ) K)
    (hv : Controlled (2*P.κ) v) {x : Site (a*P.L)} (hr : At x v) (z : ℂ) :
    ∀ X, ∀ φ ∈ periodicSet a,
      (torusStep a A g m n (K+z • v) - torusStep a A g m n K) X φ =
      (z • (torusStep a A g m n (K+v) - torusStep a A g m n K)) X φ := by
  intro X φ hp
  have had {p : Activities (a*P.L)} (h₀ : Controlled (2*P.κ) p) :=
    (h₀.unweighted (a := a) (A := A) (r := fun _ => 1) (fun _ => le_rfl)).admissible
      ha h n room.triple (powers_one A a) hp
  have ha' := had (hK.add hv)
  change (actual a A g m n φ).Admissible (lawAt A a)
    (inNoise (L := P.L) ε φ K + inNoise (L := P.L) ε φ v) at ha'
  exact congrFun (Slice.output_line ha' (had hK) (inNoise_at hr φ) z) X


include room ha h hw in
lemma price_corner {t : Finset ι} (ht : t ⊆ s) (z : ι → ℂ) :
    NormBound A (2*P.κ)
      (corners (torusK A g m n (a*P.L)) (Point.Labels.scaled w z) t)
      (threshold P / 3 + ∑ i ∈ t, ‖z i‖ * c i) :=
  (norm_bulk room h n (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))).double.add
    (NormBound.sum (fun i hi => (hw i (ht hi)).scale (z i)))

include room ha h hw hx in
theorem scaled_eval (z : ι → ℂ) (X : Finset (Site a)) {φ : Sm} (hp : φ ∈ periodicSet a) :
    torusGroup a A g m n (Point.Labels.scaled w z) s X φ =
      (∏ i ∈ s, z i) * torusGroup a A g m n w s X φ := by
  let f := fun K => torusStep a A g m n K X φ
  let K := torusK A g m n (a*P.L)
  have hs : Separate f K w s := by
    intro i hi t ht _ u d V
    obtain ⟨x,hx⟩ := hx i hi
    exact torus_line room ha h n (price_corner room ha h n hw ht u).controlled
      (hw i hi).controlled hx d X φ hp
  have he (v : ι → Activities (a*P.L)) :
      torusGroup a A g m n v s X φ = Point.Labels.mixed f K v s := by
    rw [group_eq]
    simp only [Point.Labels.mixed,Point.Labels.coeff,Finset.sum_apply,Pi.smul_apply]
    rfl
  rw [he,he,hs.scale z,smul_eq_mul]

include room ha h hw in
lemma group_supported : Supported (torusGroup a A g m n w s) := by
  intro X hX
  funext φ
  rw [group_eq]
  simp only [Point.Labels.mixed,Point.Labels.coeff,Finset.sum_apply,Pi.smul_apply]
  refine sum_eq_zero fun t ht => ?_
  have hc := price_corner room ha h n hw (mem_powerset.mp ht) (fun _ => 1)
  have hv : Point.Labels.scaled w (fun _ => 1) = w := by ext i Y ψ; simp [Point.Labels.scaled]
  rw [hv] at hc
  have hk : Supported (inNoise (L := P.L) ε φ
      (corners (torusK A g m n (a*P.L)) w t)) := by
    intro Y hy; funext ζ; simp [inNoise,hc.2.1 Y hy]
  rw [torusStep,Slice.output_supported _ _ (by exact_mod_cast P.L1) hk X hX,smul_zero]

def groupScale (P : Plan N) (s : Finset ι) (c : ι → ℝ) :=
  threshold P / (3 * (1 + ∑ i ∈ s, |c i|))

lemma scale_pos_group (P : Plan N) (s : Finset ι) (c : ι → ℝ) :
    0 < groupScale P s c := div_pos (threshold_pos _) (by positivity)

def groupBound (P : Plan N) (s : Finset ι) (c : ι → ℝ) :=
  ‖(((groupScale P s c:ℝ):ℂ)^s.card)⁻¹‖ * (2^s.card * (1/27))

lemma scale_group_le (P : Plan N) (c : ι → ℝ) {t : Finset ι} (ht : t ⊆ s) :
    threshold P / 3 + ∑ i ∈ t, ‖(groupScale P s c : ℂ)‖ * c i ≤ threshold P := by
  have hp := scale_pos_group P s c
  have hc := threshold_pos P
  rw [← mul_sum,Complex.norm_real,Real.norm_of_nonneg hp.le]
  have h₀ : (∑ i ∈ t, c i) ≤ 1 + ∑ i ∈ s, |c i| :=
    (sum_le_sum fun _ _ => le_abs_self _).trans
      ((sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _)).trans
        (le_add_of_nonneg_left zero_le_one))
  have he : groupScale P s c * (1 + ∑ i ∈ s, |c i|) = threshold P / 3 := by
    have hn : 0 < 1 + ∑ i ∈ s, |c i| := by positivity
    unfold groupScale
    field_simp
  linarith only [he,hc,mul_le_mul_of_nonneg_left h₀ hp.le]

include room ha he h hw hx in
theorem group_bound :
    NormBound A P.κ (torusGroup a A g m n w s) (groupBound P s c) := by
  let z := (groupScale P s c : ℂ)
  let v := Point.Labels.scaled w (fun _ => z)
  have hs : NormBound A P.κ (torusGroup a A g m n v s) (2^s.card * (1/27)) := by
    rw [group_eq,Point.Labels.mixed]
    refine NormBound.coefficient (fun t ht => torusStep_small room ha he h n ?_)
    exact (price_corner room ha h n hw ht (fun _ => z)).mono_price (scale_group_le P c ht)
  have hl := (group_controlled ha h room.triple he n
    (w := w) (s := s) (fun i hi => (hw i hi).controlled)).1
  obtain ⟨_,_,k,hk,hr,hj⟩ := hs.scale (z^s.card)⁻¹
  refine ⟨hl,group_supported room ha h n hw,k,hk,hr,fun X => (hj X).congr ?_⟩
  intro φ hφ
  have h₀ : z ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos_group _ _ _).ne'
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,show
    v = Point.Labels.scaled w (fun _ => z) from rfl]
  rw [scaled_eval room ha h n hw hx _ X hφ,prod_const,inv_mul_cancel_left₀ (pow_ne_zero _ h₀)]

end
end ConformalPhi4.Volume
