import ConformalQFT.BridgePeriod
import ConformalPhi4.TheoremDImages

/-! For a fixed relative displacement the fraction of pairs retained
in a large lattice box tends to one. Only finitely many displacements
enter a compactly supported covariance. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory ProbabilityTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Grid)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5600

def overlap (n : ℕ) (z : Grid) := (box 0 n).filter fun w => z+w ∈ box 0 n

lemma overlap_lower (z : Grid) :
    ∃ k : ℕ, ∀ n ≥ k, box 0 (n-k) ⊆ overlap n z := by
  obtain ⟨k,hk⟩ := exists_nat_gt (∑ i, |z i|)
  have hb (i) : |z i| < k :=
    (single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans_lt hk
  refine ⟨k,fun n hn w hw => mem_filter.mpr ⟨mem_box.mpr fun i => ?_,mem_box.mpr fun i => ?_⟩⟩
  · have := mem_box.mp hw i
    omega
  · have h₁ := hb i
    have h₂ := mem_box.mp hw i
    simp only [Pi.add_apply,Pi.zero_apply,sub_zero] at h₂ ⊢
    refine (abs_add_le (z i) (w i)).trans ?_
    omega

lemma inner_fraction (k : ℕ) :
    Tendsto (fun n => ((box 0 (n-k)).card:ℝ)/(box 0 n).card) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := 2*(k:ℝ))).div_atTop ht)
  rw [sub_zero] at h
  have h' := h.pow 3
  rw [one_pow] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [card_box,card_box,Nat.cast_pow,Nat.cast_pow,← div_pow]
  push_cast [Nat.cast_sub hn]
  congr 1
  field_simp
  ring

lemma fraction (z : Grid) :
    Tendsto (fun n => ((overlap n z).card:ℝ)/(box 0 n).card) atTop (𝓝 1) := by
  obtain ⟨k,hk⟩ := overlap_lower z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (inner_fraction k) tendsto_const_nhds
    ((eventually_ge_atTop k).mono fun n hn => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (hk n hn))) (by positivity)) ?_
  exact Eventually.of_forall fun _ =>
    div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)

lemma pairs_by_difference (f : Grid → ℝ) {S : Finset Grid} (hs : ∀ z ∉ S, f z = 0) (n : ℕ) :
    (∑ w ∈ box 0 n, ∑ z ∈ box 0 n, f (z-w)) =
      ∑ z ∈ S, ((overlap n z).card:ℝ) * f z := by
  have he (w : Grid) : (∑ z ∈ box 0 n, f (z-w)) =
      ∑ z ∈ S, if z+w ∈ box 0 n then f z else 0 := by
    rw [← sum_filter]
    let B := (box 0 n).filter fun z => z-w ∈ S
    refine Eq.trans (b := ∑ z ∈ B, f (z-w)) (sum_subset (filter_subset ..) ?_).symm ?_
    · intro z hz hn
      exact hs _ (fun h => hn (mem_filter.mpr ⟨hz,h⟩))
    refine sum_bij (fun z _ => z-w) ?_ (fun _ _ _ _ h => by simpa using congrArg (·+w) h) ?_
      (fun _ _ => rfl)
    · intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).2,by rw [sub_add_cancel]; exact (mem_filter.mp hz).1⟩
    · intro z hz
      refine ⟨z+w,mem_filter.mpr ⟨(mem_filter.mp hz).2,?_⟩,add_sub_cancel_right ..⟩
      rw [add_sub_cancel_right]; exact (mem_filter.mp hz).1
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma pair_limit (f : Grid → ℝ) {S : Finset Grid} (hs : ∀ z ∉ S, f z = 0) :
    Tendsto (fun n => (∑ w ∈ box 0 n, ∑ z ∈ box 0 n, f (z-w)) / (box 0 n).card)
      atTop (𝓝 (∑' z, f z)) := by
  simp only [pairs_by_difference f hs,tsum_eq_sum hs,Finset.sum_div]
  refine tendsto_finsetSum S fun z _ => ?_
  simpa only [one_mul,div_mul_eq_mul_div] using (fraction z).mul_const (f z)

end
end ConformalQFT.Lattice.Bridge
