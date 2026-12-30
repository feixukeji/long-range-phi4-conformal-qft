import ConformalPhi4.Point.UnitMap

/-! 同层可发生多次收集。每次只花掉一部分指数权，
因而可在固定阶数上保留统一的正距离增益。 -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Dynamics Classical
set_option maxHeartbeats 1500000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m a p t d : ℝ} {A : D.Dynamics P ε} {κ : ℝ} {u : Data A}
  {x y : Blk} {L i : ℕ}

lemma weight_drop (ht : 0 ≤ t) (p : ℝ) (X : Finset Blk) (hd : d/2 ≤ X.card) :
    polymerWeight L p X ≤ ENNReal.ofReal ((2:ℝ)^(-t*d/2)) * polymerWeight L (p+t) X := by
  unfold polymerWeight
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith only [mul_le_mul_of_nonneg_left hd ht])) (by positivity))

lemma polymer_drop (ht : 0 ≤ t) (p : ℝ) (f : Finset Blk → ℝ≥0∞)
    (h : ∀ X, IsPoly L i X → f X ≠ 0 → d/2 ≤ X.card) :
    polymerNorm L i p f ≤ ENNReal.ofReal ((2:ℝ)^(-t*d/2)) * polymerNorm L i (p+t) f := by
  rw [← polymerNorm_mul]
  unfold polymerNorm
  refine iSup_mono fun x => ENNReal.tsum_le_tsum fun X => ?_
  by_cases hx : f X.val = 0
  · simp [hx]
  rw [mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_drop ht p _ (h X.val X.property.1 hx)) zero_le

lemma ActivityBall.discount (ht : 0 ≤ t) (hb : ActivityBall A i (p+t) κ u a)
    (hx : ∀ X, x ∉ X → ∀ φ, u X φ = 0) (hy : ∀ X, y ∉ X → ∀ φ, u X φ = 0)
    (hd : d = 0 ∨ BlockGap {x} {y} d) :
    ActivityBall A i p κ u ((2:ℝ)^(-t*d/2)*a) := by
  refine ⟨mul_nonneg (by positivity) hb.nn,hb.support,hb.regular,?_⟩
  rw [ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb.large_le zero_le)
  refine polymer_drop (L := P.L) (i := i) (d := d) ht p (fun X => fieldNorm A.S.rg.h κ (u X)) fun X hX h => ?_
  have hh : u X ≠ fun _ => 0 := by
    intro he
    apply h
    simp only [he,fieldNorm]
    simp
  rcases hd with rfl|hg
  · simp
  obtain ⟨j,hj⟩ := hg x (mem_singleton_self _) y (mem_singleton_self _)
  have hx' : x ∈ X := by_contra fun hn => hh (funext (hx X hn))
  have hy' : y ∈ X := by_contra fun hn => hh (funext (hy X hn))
  linarith [polymer_diameter P.odd.pos hX hx' hy' j]

lemma ActivityBall.drop (h : ActivityBall A i p κ u a) (ht : t ≤ p) :
    ActivityBall A i t κ u a :=
  ⟨h.nn,h.support,h.regular,(polymerNorm_weight_mono (L := P.L) (i := i) ht (fun X => fieldNorm A.S.rg.h κ (u X))).trans h.large_le⟩

theorem bulk_half (h : D.BulkSpare P 10 ε) (H : A.Critical g m) (n : ℕ) (hp : p ≤ 9) :
    ActivityBall A 0 p P.κ (A.bulkInput g m n) (1/2) := by
  obtain ⟨K,hK⟩ := H.represents n
  refine ⟨by norm_num,stepInputK_supported _ (H.adm n).support,
    fun X => ⟨K X,congrFun hK X⟩,?_⟩
  have ht : large A 0 (p+1) P.κ (A.bulkInput g m n) ≤ ENNReal.ofReal 1 :=
    (polymerNorm_weight_mono (by linarith : p+1 ≤ 10) _).trans (h A g m H n)
  refine (polymer_drop (d := 2) (L := P.L) (i := 0) zero_le_one p
    (fun X => fieldNorm A.S.rg.h P.κ (A.bulkInput g m n X)) ?_).trans
    ((mul_le_mul_of_nonneg_left ht zero_le).trans_eq ?_)
  · intro X hX _
    have h : (1:ℝ) ≤ X.card := by exact_mod_cast (show 1 ≤ X.card from card_pos.mpr hX.1.1)
    norm_num at h ⊢
    exact h
  rw [ENNReal.ofReal_one,mul_one]
  norm_num

end
end ConformalPhi4.Volume
