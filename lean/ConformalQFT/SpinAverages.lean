import ConformalQFT.SpinScaling
import ConformalQFT.SpinScales
import ConformalQFT.SpinGibbs

/-! Correlation averages at a scaling limit. A uniformly bounded
second moment for a single positive test suffices to rule out a strictly
positive lower limit of the two-point function. -/
open MeasureTheory Set Filter Topology
namespace ConformalQFT.Lattice
open ConformalPhi4 SpinScaling
open private SpinScaling.second from ConformalQFT.SpinScalingMoment
noncomputable section
set_option maxHeartbeats 1400000

variable {π : State} {ν : Law} {Δ : ℝ}

def meanSquare (π : State) (E : Finset Site) :=
  (∑ x ∈ E, ∑ y ∈ E, pair π (y-x)) / (E.card:ℝ)^2

lemma meanSquare_nonneg (hp : PairMoments π) (E : Finset Site) :
    0 ≤ meanSquare π E :=
  div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => (hp _).2) (sq_nonneg _)

private lemma unit_box (n : ℕ) (hn : 0 < (n:ℝ)) (z : Site) (hz : z ∈ cube n) :
    ‖(n:ℝ)⁻¹ • embed z‖ ≤ 2 := by
  rw [norm_smul_of_nonneg (by positivity),inv_mul_le_iff₀ hn]
  have h : ‖embed z‖^2 ≤ ∑ _i : Fin 3, (n:ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    change |(z i:ℝ)| ≤ n
    exact_mod_cast abs_le.mpr (SpinTemper.mem_cube.mp hz i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  nlinarith [norm_nonneg (embed z),sq_nonneg (n:ℝ)]

theorem meanSquare_zero
    (hs : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hp : PairMoments π) (hd : 0 < Δ)
    (h₂ : ∀ f : Test, HasCompactSupport f → Tendsto (fun Λ => ∫ σ, (sampled Δ Λ f σ)^2 ∂π)
      atTop (𝓝 (∫ φ, (φ f)^2 ∂ν))) :
    Tendsto (fun n => meanSquare π (cube n)) atTop (𝓝 0) := by
  let χ : ContDiffBump (0:R3) := ⟨2,3,by norm_num,by norm_num⟩
  let f : Test := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  have hc : HasCompactSupport f := χ.hasCompactSupport
  have ht := (h₂ f hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hv : Tendsto (fun n : ℕ => ((n:ℝ)^(-Δ))^2) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hd).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
  have hr := hv.mul ht
  rw [zero_mul] at hr
  refine squeeze_zero' (Eventually.of_forall fun _ => meanSquare_nonneg hp _) ?_ hr
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let b (z : Site) := if z ∈ cube n then ((cube n).card:ℝ)⁻¹ else 0
  have hb (z : Site) : |b z| ≤ (n:ℝ)^(-Δ) *
      ((n:ℝ)^(Δ-3) * f ((n:ℝ)⁻¹ • embed (z-0))) := by
    rw [sub_zero,← mul_assoc,← Real.rpow_add hn',show -Δ+(Δ-3) = -3 by ring,
      Real.rpow_neg hn'.le,Real.rpow_ofNat]
    by_cases hz : z ∈ cube n
    · have he : f ((n:ℝ)⁻¹ • embed z) = 1 :=
        χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (unit_box n hn' z hz))
      rw [he,mul_one,show b z = _ from if_pos hz,abs_of_nonneg (by positivity),
        SpinTemper.card_cube]
      apply inv_anti₀ (by positivity)
      push_cast
      exact pow_le_pow_left₀ hn'.le (by linarith) _
    rw [show b z = 0 from if_neg hz,abs_zero]
    exact mul_nonneg (by positivity) χ.nonneg
  have h := (compare_sample hs hp Δ hn' (cube n) f hc 0 ((n:ℝ)^(-Δ)) b hb).2
  rw [(SpinScaling.second hs hp (cube n) b).2] at h
  refine le_trans (le_of_eq ?_) h
  rw [meanSquare,Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [b,if_pos hx,if_pos hy,div_eq_mul_inv,mul_inv,sq,mul_comm]

private lemma lower_average (hp : PairMoments π) (E D : Finset Site)
    {c : ℝ} (hc : 0 < c) (h : ∀ z ∉ D, c ≤ pair π z)
    (he : 2*D.card ≤ E.card) (hne : 0 < E.card) :
    c/2 ≤ meanSquare π E := by
  have row (x : Site) : (E.card:ℝ) * (c/2) ≤ ∑ y ∈ E, pair π (y-x) := by
    let S := E.filter fun y => y-x ∉ D
    have hd : (E.filter fun y => y-x ∈ D).card ≤ D.card := by
      exact Finset.card_le_card_of_injOn (fun y => y-x)
        (fun y hy => (Finset.mem_filter.mp hy).2) (fun _ _ _ _ h => sub_left_injective h)
    have hcard : E.card ≤ 2*S.card := by
      have ha := Finset.card_filter_add_card_filter_not (s := E) (fun y => y-x ∈ D)
      unfold S
      omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun y => y-x ∉ D) E) (fun _ _ _ => (hp _).2))
    refine le_trans ?_ (Finset.sum_le_sum (s := S) (fun y hy => h _ (Finset.mem_filter.mp hy).2))
    rw [Finset.sum_const,nsmul_eq_mul]
    have h' : (E.card:ℝ) ≤ 2*S.card := by exact_mod_cast hcard
    linarith [mul_le_mul_of_nonneg_right h' hc.le]
  rw [meanSquare,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Finset.sum_le_sum fun x (_ : x ∈ E) => row x)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem arbitrarily_small_pairs (hp : PairMoments π)
    (hm : Tendsto (fun n => meanSquare π (cube n)) atTop (𝓝 0))
    (D : Finset Site) {c : ℝ} (hc : 0 < c) :
    ∃ z ∉ D, pair π z < c := by
  by_contra! h
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop (2*D.card)).and
    (hm.eventually_lt_const (half_pos hc))).exists
  refine he.not_ge (lower_average hp (cube n) D hc h ?_ ?_)
  · rw [SpinTemper.card_cube]
    exact hn.trans ((show n ≤ 2*n+1 by omega).trans (Nat.le_self_pow (by decide) _))
  · rw [SpinTemper.card_cube]; positivity

end
end ConformalQFT.Lattice
