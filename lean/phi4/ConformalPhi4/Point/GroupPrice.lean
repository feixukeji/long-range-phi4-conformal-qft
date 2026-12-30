import ConformalPhi4.Point.GroupBall

/-! 固定阶多标记估计。输入半径按 β 在标签之间均分，
常数允许依赖于阶数，不缩小 ε 的适用范围。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics Classical Point.Labels
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {ι : Type} [DecidableEq ι]
  {s : Finset ι} {U : PairPlan P} {b : ι → Blk} {a : ι → ℝ} {i j : ι}

def share (U : PairPlan P) (r : ℕ) := U.β / (4*((r:ℝ)+1))
lemma share_pos (U : PairPlan P) (r : ℕ) : 0 < share U r :=
  div_pos U.bp (by positivity)

def mergeCost (U : PairPlan P) (r : ℕ) :=
  (share U r ^ r)⁻¹ * (2^r * (markRate U * share U r))

lemma mergeCost_pos (U : PairPlan P) (r : ℕ) : 0 < mergeCost U r := by
  have := share_pos U r
  have := markRate_pos U
  unfold mergeCost; positivity

variable (v : ∀ i, A.V (b i)) (n : ℕ) (R : U.Ready D ε) (H : A.Critical g m)
  (h : ∀ j ∈ s, Anchored.size (v j) ≤ a j) (ha : ∀ j ∈ s, 0 < a j)

include R H h ha in
theorem group_price (hi : i ∈ s) :
    ActivityBall A 1 11 P.κ (groupMark A g m n (markValues v) s)
      (mergeCost U s.card * ∏ j ∈ s, a j) := by
  let δ := share U s.card
  let z := fun i => ((δ / a i : ℝ) : ℂ)
  have hd : 0 < δ := share_pos _ _
  have he (j) (hj : j ∈ s) : ‖z j‖ = δ / a j := by
    rw [show z j = ((δ / a j : ℝ):ℂ) from rfl,Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hd.le (ha j hj).le)]
  have hv (j) (hj : j ∈ s) : ‖z j‖ * Anchored.size (v j) ≤ δ := by
    rw [he j hj]
    exact (mul_le_mul_of_nonneg_left (h j hj) (div_nonneg hd.le (ha j hj).le)).trans_eq
      (div_mul_cancel₀ _ (ha j hj).ne')
  have hs (t) (ht : t ⊆ s.erase i) : ∑ j ∈ t, ‖z j‖ * Anchored.size (v j) ≤ U.β/4 := by
    have hh : t ⊆ s := ht.trans (erase_subset ..)
    refine (sum_le_sum (fun j hj => hv j (hh hj))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hh' : (t.card:ℝ) ≤ s.card+1 :=
      (Nat.cast_le.mpr (card_le_card hh)).trans (le_add_of_nonneg_right zero_le_one)
    refine (mul_le_mul_of_nonneg_right hh' hd.le).trans_eq ?_
    unfold δ share
    field_simp
  have hn := scaled_group v n R H hi z hs
  have hk : ActivityBall A 1 11 P.κ (groupMark A g m n (scaled (markValues v) z) s)
      (2^s.card * (markRate U * δ)) := by
    refine hn.mono (mul_le_mul (pow_le_pow_right₀ one_le_two (card_le_card (erase_subset ..)))
      ?_ (by have := markRate_pos U; have := apply_nonneg Anchored.size (v i); positivity) (by positivity))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv i hi) (markRate_pos _).le
  have hw : ∏ j ∈ s, a j > 0 := prod_pos ha
  have hz : ‖∏ j ∈ s, z j‖ = δ^s.card / ∏ j ∈ s, a j := by
    rw [norm_prod,prod_congr rfl he,prod_div_distrib,prod_const]
  have hz' : (∏ j ∈ s, z j) ≠ 0 := norm_pos_iff.mp (hz.trans_gt (by positivity))
  have ht := hk.smul (∏ j ∈ s, z j)⁻¹
  have heq : groupMark A g m n (scaled (markValues v) z) s =
      (∏ j ∈ s, z j) • groupMark A g m n (markValues v) s :=
    (separate_step v n R H s).scale z
  rw [heq,inv_smul_smul₀ hz',norm_inv,hz,inv_div] at ht
  refine ht.mono (le_of_eq ?_)
  unfold mergeCost δ
  ring

include R H in
lemma group_carries (hi : i ∈ s) (hj : j ∈ s) :
    AtMark A 1 (cover P.L {b i} ∪ cover P.L {b j}) (groupMark A g m n (markValues v) s) := by
  have h₁ := group_root v n R H hi
  have h₂ := group_root v n R H hj
  refine ⟨h₁.support,fun X hx φ => ?_,h₁.regular⟩
  by_cases h : up (L := P.L) (b i) ∈ X
  · exact h₂.anchored X (fun h' => hx (by rw [cover,cover,image_singleton,image_singleton]; exact union_subset (singleton_subset_iff.mpr h) (singleton_subset_iff.mpr h'))) φ
  exact h₁.anchored X h φ

include R H h ha in
theorem group_decay (hi : i ∈ s) (hj : j ∈ s) {d : ℝ}
    (hd : d = 0 ∨ BlockGap (cover P.L {b i}) (cover P.L {b j}) d) :
    large A 0 1 P.κ (Projection.toFineLayer P.L (groupMark A g m n (markValues v) s)) ≤
      ENNReal.ofReal ((2:ℝ)^(-d/2) * (mergeCost U s.card * ∏ j ∈ s, a j)) := by
  have hm := group_carries v n R H hi hj
  have hv := (group_price v n R H h ha hi)
  rw [Projection.rename_apply,large,
    relabelRemainder_globalFieldNorm P.odd.pos _ _ _ (fun X _ => (hm.2.2 X).fixed.smooth 0),
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^(-d/2:ℝ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv.large_le zero_le)
  exact PairPlan.distance ((singleton_nonempty _).image _) ((singleton_nonempty _).image _)
    hm hd (by norm_num : (1:ℝ) ≤ 10) _ (fun X hx => by simp [hx,fieldNorm])

end
end ConformalPhi4.Volume
