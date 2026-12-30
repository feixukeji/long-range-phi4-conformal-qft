import ConformalPhi4.WardBulkAssembly

/-! The mixed-norm estimate for any anchored mark at depth one.
The distance factor in the contact term comes from the output. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hx : y ∈ X)
  (hj : Located X j) (ht : mass j ≤ T)
  {w : Family A} {a t δ : ℝ} (hw : Volume.Input A (2*P.κ) X w)
  (hr : RealData (values w)) (ha : 0 ≤ a)
  (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
  (v : A.RealV) (hv : Anchored.size v.val ≤ t)
  (hd : δ = 0 ∨ BlockGap (cover P.L X) (cover P.L {Δ₀}) δ)

variable {q : ℝ} (hf : TestAt x R M f) (hr' : R+2 ≤ (r:ℝ)) (hm : mass (f ∘ euclid) ≤ T)
open MobileSource
include F in
lemma contact_zero_star (n : ℕ) (hX : IsPoly P.L 0 X) (v : A.RealV) :
    Volume.star A 0 0 (contact A g m n X v.val.val) ≤
      ENNReal.ofReal (fillPrice P X * Anchored.starNorm v.val) := by
  obtain ⟨k,hk⟩ := F.critical.represents n
  have hs : SupportedOnPolymers P.L 0 (fun Y => k Y) := by
    rw [hk]; exact stepInputK_supported _ (F.critical.adm n).support
  have h := (F.critical.unit_rates F.small.1.1 n).2
  rw [← hk] at h
  have hk₁ := h.trans (ENNReal.ofReal_le_ofReal (by linarith [F.units.2] : unitStar P ε ≤ 1))
  have hf : globalCost P.L 0 0 A.S.rg.t none (fun X => A.representative v.val X) ≠ ⊤ := by
    rw [rep_eq]; exact (Anchored.spec v.val).star
  have hb := (Fill.join_bounds (F.critical.physical_good F.small.1.1 n hX) P.odd hs
    (rep_support v.val) hX (rep_anchor v.val) (zero_le_one.trans A.ref_one) (.inr rfl)
    (q := none) (by simp) hf zero_lt_one le_rfl hk₁ rfl).1
  rw [rep_eq] at hb
  rw [contact_eq (K := k) hk,ENNReal.ofReal_mul (fill_pos P X).le,Anchored.star_eq]
  exact hb


include G hj ht hw hr ha hd in
theorem Context.span_star (n : ℕ)
    (hv : AtMark A 0 {Δ₀} (values w)) (hb : U.charge A w ≤ ENNReal.ofReal a) :
    |finalValue A g m n 1 j (values w)| ≤ (2:ℝ)^(-δ/2) * (stepPrice U T * a) := by
  let V := oneMark A g m n j (values w)
  let z := shellImage A g m n j (values w)
  have h₀ : Volume.Input A (2*P.κ) {Δ₀} w :=
    ⟨Wick.single_poly _ rfl,hv,hw.2.2⟩
  have h₁ : AtMark A 1 (cover P.L {Δ₀}) V :=
    G.ready.source.at_mark F.critical h₀ (Joint.source_noise A.J.M hj.1 ht).1 n
  obtain ⟨h₂,_,h₃⟩ := weighted_step F.critical G.ready hj ht n hw
  have ho : AtMark A 1 (cover P.L X ∪ cover P.L {Δ₀}) V := by
    refine ⟨h₁.1,fun Y hn φ => ?_,h₁.2.2⟩
    by_cases hy : cover P.L X ⊆ Y
    · exact h₁.2.1 _ (fun h => hn (union_subset hy h)) φ
    exact h₂.2.1 _ hy φ
  have hg := PairPlan.distance (hw.1.1.1.image _) (h₀.1.1.1.image _) ho hd
    (by norm_num : (0:ℝ) ≤ 10) (fun X => zeroFieldNorm A.S.rg.t (V X))
    (fun X h => by simp [h,zeroFieldNorm])
  have hp := step_pos U T
  let c := (2:ℝ)^(-δ/2) * (stepPrice U T * a)
  have hc : Volume.star A 0 0 z ≤ ENNReal.ofReal c := by
    unfold z shellImage Volume.star c
    rw [rename_apply,relabelRemainder_globalZeroNorm P.odd.pos _ _
      (fun X _ => (h₁.2.2 X).fixed.smooth 0),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hp.le]
    exact hg.trans (mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_left hb zero_le)) zero_le)
  have hn : 0 ≤ c := by unfold c; positivity
  have hx : Δ₀ ∈ nextRegion P.L {Δ₀} := by
    have h := next_mem P.L (mem_singleton_self Δ₀)
    rwa [parent_origin P] at h
  have hreal : RealData z := (oneMark_real F.critical hr n j).relabel
  exact G.at_terminal (relabel_support h₁) hx hreal rfl hn hc (n+1)

include G hf hr' hm in
lemma Context.contact_mixed (n : ℕ) (v : A.RealV)
    (hd : δ = 0 ∨ BlockGap (cover P.L (boxAt x r)) (cover P.L {Δ₀}) δ) :
    |finalValue A g m n 1 (f ∘ euclid) (mobileInitial A g m n r x f v)| ≤
      stepPrice U T * (translatedPrice D U M r * (fillPrice P (blocks r) *
        (2:ℝ)^(-δ/2) * A.combined v.val)) := by
  let Y := boxAt x r
  have hY := boxAt_poly P.odd.pos x r
  let a := fillPrice P (blocks r) * A.combined v.val
  have hp := (fill_pos P (blocks r)).le
  have ha := combined_nn v.val
  have hu := contact_support F.critical hY F.small.1.1 n v.val
  obtain ⟨hz,_,_,w,he,hw,hv⟩ := fixed_shift (F := F) hf hr' n v
  rw [← he] at hz ⊢
  have hL := contact_zero_weight (F := F) n hY v
  have ht := contact_zero_star (F := F) n hY v
  have hc := translated_charge hf hr' hu (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht) U n he
  have h₁ : mixed A 0 P.κ (contact A g m n Y v.val.val) ≤ ENNReal.ofReal a := by
    unfold a combined
    rw [mul_max_of_nonneg _ _ hp,ENNReal.ofReal_max]
    refine max_le (ht.trans (le_trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (fill_box P x r) (apply_nonneg _ _))) (le_max_left _ _))) ?_
    refine (mul_le_mul_of_nonneg_left hL zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _),mul_left_comm]
    exact le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (fill_box P x r) (mul_nonneg (sq_nonneg _) (apply_nonneg _ _)))) (le_max_right _ _)
  have ht' := translated_pos U D hf.2.1 r
  have hb := hc.trans (mul_le_mul_of_nonneg_left h₁ zero_le)
  rw [← ENNReal.ofReal_mul ht'.le] at hb
  have hn := mul_nonneg ht'.le (mul_nonneg hp ha)
  exact (G.span_star ((hf.encloses hr').located hf.bounded.compact) hm hw hz hn hd n hv hb).trans_eq
    (by ring)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
