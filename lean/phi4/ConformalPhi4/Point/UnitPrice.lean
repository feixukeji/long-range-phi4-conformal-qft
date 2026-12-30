import ConformalPhi4.Point.Reserve

/-! 任意阶单位收集的无限格界。每个参与插入自己提供一份半径，
使用小于等于一的聚合物权，在不同收集之间可以逐渐降低。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics Polymer Classical
open Point.Labels
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C H p : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {ι : Type} [DecidableEq ι] {s : Finset ι} {F : Dynamics.Frame A g m C H}
  {X B : Finset Blk} {y : Blk} {n : ℕ} {b : ι → Blk} {a : ι → ℝ}

def unitRadius (r : ℕ) := (2*((r:ℝ)+1))⁻¹

lemma unitRadius_pos (r : ℕ) : 0 < unitRadius r := by unfold unitRadius; positivity

def unitCost (P : Plan N) (r : ℕ) :=
  (unitRadius r ^ r)⁻¹ * (2^r * Fill.unitPrice (Fill.base P.L 1) 1 8)

lemma unitCost_pos (P : Plan N) (r : ℕ) : 0 < unitCost P r := by
  have := unitRadius_pos r
  have := zero_lt_one.trans P.L1
  unfold unitCost Fill.unitPrice Fill.base; positivity

lemma attach_ball (F : Dynamics.Frame A g m C H) (n : ℕ) (hB : IsPoly P.L 0 B)
    (h₈ : B.card ≤ 8) (hp : 0 ≤ p) (hp' : p ≤ 1) {u : Data A}
    (hu : ActivityBall A 0 p P.κ u 1) :
    ActivityBall A 0 p P.κ (attach A g m n B u) (Fill.unitPrice (Fill.base P.L 1) 1 8) := by
  let K : Family A := fun X => (hu.regular X).choose
  have hk : values K = u := funext fun X => (hu.regular X).choose_spec
  have hs : SupportedOnPolymers P.L 0 (values K) := hk.symm ▸ hu.support
  have hn : large A 0 p P.κ (values K) ≤ ENNReal.ofReal 1 := by rw [hk]; exact hu.large_le
  have hg := F.critical.physical_good F.small.1.1 n hB
  obtain ⟨i,hi⟩ := hB.1.1
  have hh := hg.pure_anchored hB hi A.radius_pos.le (zero_le_one.trans A.ref_one) P.κp.le
  have ht := Fill.unit_global_weight hg P.odd hs hB A.radius_pos.le (.inl rfl) (q := some P.κ)
    (by simpa using P.κp.le) hp hn
  have hl : 1 ≤ Fill.base P.L p :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two hp) (one_le_pow₀ P.L1.le)
  have h₁ : Fill.base P.L p ≤ Fill.base P.L 1 :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hp') (by positivity)
  rw [← hk,attach_eq]
  refine ⟨by unfold Fill.unitPrice Fill.base; positivity,?_,
    fun X => (hh.regular X).add (hg.correction_regular X),?_⟩
  · intro X hx φ
    simp only [BMS.Unit.mark,Pi.add_apply,hh.support X hx φ,
      BMS.Unit.correction_support hB hs X hx φ,zero_add]
  refine ht.trans (ENNReal.ofReal_le_ofReal ((Fill.price_mono hl zero_le_one h₈).trans ?_))
  have := zero_le_one.trans hl
  unfold Fill.unitPrice
  gcongr

variable (v : ∀ i, A.V (b i))
omit [DecidableEq ι] in
lemma separate_attach (g m : ℝ) (n : ℕ) (B : Finset Blk) (s : Finset ι) :
    Separate (attach A g m n B) (A.bulkInput g m n) (markValues v) s := by
  intro i hi t ht hit z c
  exact attach_linear _ _ (Anchored.spec (v i)).anchor g m n B c

theorem contacts_price (G : F.Context U) (n : ℕ) (hB : IsPoly P.L 0 B) (h₈ : B.card ≤ 8)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hv : ∀ i ∈ s, large A 0 p P.κ (v i).val ≤ ENNReal.ofReal (a i))
    (ha : ∀ i ∈ s, 0 < a i) :
    ActivityBall A 0 p P.κ (contacts A g m n B (markValues v) s)
      (unitCost P s.card * ∏ i ∈ s, a i) := by
  let δ := unitRadius s.card
  let z := fun i => ((δ / a i : ℝ) : ℂ)
  have hd : 0 < δ := unitRadius_pos _
  have he (j) (hj : j ∈ s) : ‖z j‖ = δ / a j :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (div_nonneg hd.le (ha j hj).le))
  have hh (j) (hj : j ∈ s) : ActivityBall A 0 p P.κ (scaled (markValues v) z j) δ := by
    have hr : ActivityBall A 0 p P.κ (v j).val (a j) :=
      ⟨(ha j hj).le,(Anchored.spec _).support,(Anchored.spec _).regular,hv j hj⟩
    exact (hr.smul (z j)).mono (by rw [he j hj,div_mul_cancel₀ _ (ha j hj).ne'])
  have hq (t : Finset ι) (ht : t ⊆ s) :
      ActivityBall A 0 p P.κ (corners (A.bulkInput g m n) (scaled (markValues v) z) t) 1 := by
    have h₁ := bulk_half G.spare F.critical n (show p ≤ 9 by linarith)
    refine (h₁.add (ActivityBall.sum fun i hi => hh i (ht hi))).mono ?_
    rw [sum_const,nsmul_eq_mul]
    have h₂ : (t.card:ℝ) ≤ s.card+1 :=
      (Nat.cast_le.mpr (card_le_card ht)).trans (le_add_of_nonneg_right zero_le_one)
    have h₃ : ((s.card:ℝ)+1)*δ = 1/2 := by unfold δ unitRadius; field_simp
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂ hd.le]
  have hk := ActivityBall.coefficient (s := s) (w := fun t => attach A g m n B
    (corners (A.bulkInput g m n) (scaled (markValues v) z) t))
    (fun t ht => attach_ball F n hB h₈ hp hp' (hq t ht))
  have hw : ∏ j ∈ s, a j > 0 := prod_pos ha
  have hz : ‖∏ j ∈ s, z j‖ = δ^s.card / ∏ j ∈ s, a j := by
    rw [norm_prod,prod_congr rfl he,prod_div_distrib,prod_const]
  have hz' : (∏ j ∈ s, z j) ≠ 0 := norm_pos_iff.mp (hz.trans_gt (by positivity))
  have ht := hk.smul (∏ j ∈ s, z j)⁻¹
  have heq := (separate_attach v g m n B s).scale z
  unfold Point.Labels.mixed at heq
  rw [heq,inv_smul_smul₀ hz',norm_inv,hz,inv_div] at ht
  refine ht.mono (le_of_eq ?_)
  unfold unitCost δ
  ring

end
end ConformalPhi4.Volume
