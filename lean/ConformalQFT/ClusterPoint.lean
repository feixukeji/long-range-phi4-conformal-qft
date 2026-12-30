import ConformalQFT.ClusterPointRadial
import ConformalQFT.ClusterPointExterior
import ConformalQFT.Euclidean

/-! Clustering of distinct point insertions by radial evolution. -/

namespace ConformalQFT.Radial
open MeasureTheory ConformalPhi4 Filter Topology Set
noncomputable section

namespace ClusterPoint

variable {ν : Law} {S : Moments} {Δ : ℝ} {n m : ℕ}

/-- Translate once so that none of the interior points is the origin, then
fix a scale which puts the whole list in the punctured unit ball. -/
lemma prepare (y : Fin m → R3) :
    ∃ (b : R3) (α : ℝ), 0 < α ∧ ∀ i, ‖α • (y i + b)‖ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨b, hb⟩ := exists_norm_eq R3 (by positivity : 0 ≤ ‖y‖ + 1)
  have hne (i) : y i + b ≠ 0 := by
    intro h
    have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, hb] at he
    linarith [norm_le_pi_norm y i]
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ‖r • (y i + b)‖ < 1 := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun r : ℝ => ‖r • (y i + b)‖) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.smul continuous_const).norm :
        Continuous fun r : ℝ => ‖r • (y i + b)‖).tendsto 0
    exact eventually_nhdsWithin_of_eventually_nhds (ht.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨α, hα, ha⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  refine ⟨b, α, hα, fun i => ⟨?_, ha i⟩⟩
  exact norm_pos_iff.mpr (smul_ne_zero (show 0 < α from hα).ne' (hne i))

lemma annulus (x : Fin n → R3) (b : R3) :
    ∀ᶠ a in cocompact R3, ∀ i, ‖(2/‖a‖) • (x i + (b-a))‖ ∈ Icc (3/2 : ℝ) 3 := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (4 * ‖x i + b‖)] with a ha
  have hpos : 0 < ‖a‖ := by linarith [norm_nonneg (x i + b)]
  rw [← add_sub_assoc, norm_smul_of_nonneg (by positivity), div_mul_eq_mul_div, mem_Icc,
    le_div_iff₀ hpos, div_le_iff₀ hpos]
  have hlo := norm_sub_norm_le a (x i + b)
  rw [norm_sub_rev] at hlo
  constructor <;> linarith [norm_sub_le (x i + b) a]

private lemma rescale (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (x z : Fin n → R3) (b : R3) {r : ℝ} (hr : 0 < r) (hz : z ∈ Conf _ _)
    (he : ∀ i, z i = r • (x i + b)) : S n x = r^(Δ*n) * S n z := by
  have hx : x ∈ Conf _ _ := fun i j hij => hz (by rw [he i, he j, hij])
  have hb : (fun i => x i + b) ∈ Conf _ _ := fun _ _ h => hx (add_right_cancel h)
  have ht : S n (fun i => x i + b) = S n x :=
    euclidean hi hs n (LinearIsometryEquiv.refl ℝ R3) b x hx
  rw [funext he, Euclidean.scale hi hs _ _ hr _ hb, ht, ← mul_assoc, ← Real.rpow_add hr,
    mul_comm Δ, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Apply the same translation and dilation to the joined list and to each
factor. Only the interior list has the additional radial time evolution. -/
lemma recenter (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (X Y : Tuple) (x : Fin X.n → R3) (y : Fin Y.n → R3)
    (a b : R3) {α u r : ℝ} (hα : 0 < α) (hu : u ∈ Ioc (0 : ℝ) 1) (hr : 0 < r)
    (hr' : u * α = r)
    (hX : ∀ i, J (X.x i) = r • (x i + (b-a))) (hY : ∀ j, Y.x j = α • (y j + b)) :
    S (X.n+Y.n) (Fin.append x (fun i => y i + a)) - S X.n x * S Y.n y =
      r^(Δ*X.n) * α^(Δ*Y.n) * (u^(Δ*Y.n) * S (X.n+Y.n) (joined X Y u) -
        S X.n (J ∘ X.x) * S Y.n Y.x) := by
  have hxy (i) : joined X Y u i =
      r • (Fin.append x (fun j => y j + a) i + (b-a)) := by
    cases i using Fin.addCases with
    | left i => simpa only [joined, Fin.append_left, Function.comp_apply] using hX i
    | right j =>
      rw [joined, Fin.append_right, Fin.append_right, hY, smul_smul, hr']
      congr 1
      abel
  have hscale : r^(Δ*((X.n+Y.n : ℕ) : ℝ)) = r^(Δ*X.n) * α^(Δ*Y.n) * u^(Δ*Y.n) := by
    rw [mul_assoc, ← Real.mul_rpow hα.le hu.1.le, mul_comm α u, hr', ← Real.rpow_add hr,
      Nat.cast_add, mul_add]
  rw [rescale hi hs _ _ _ hr (joined_conf X Y hu) hxy,
    rescale hi hs x (J ∘ X.x) (b-a) hr (J_injective.comp X.distinct) hX,
    rescale hi hs y _ b hα Y.distinct hY, hscale]
  ring

end ClusterPoint

open ClusterPoint

/-- The first radial gap gives clustering for two arbitrary lists of
distinct points, including empty lists. -/
theorem points_cluster {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (hd : Δ ∈ Set.Ioo (1/50:ℝ) 1) (hn : Flow.FC.NearestNeighborBound Δ S)
    (h₀ : ∀ x, S 0 x = 1) (h₁ : ∀ x, S 1 x = 0) (hgap : Spectrum Δ S) :
    ∀ (n m : ℕ) (x : Fin n → R3) (y : Fin m → R3), x ∈ Conf (Fin n) R3 → y ∈ Conf (Fin m) R3 →
      Tendsto (fun a : R3 => S (n+m) (Fin.append x (fun i => y i + a))) (cocompact R3)
        (𝓝 (S n x * S m y)) := by
  intro n m x y hx hy
  have hΔ : 0 < Δ := lt_trans (by norm_num) hd.1
  obtain ⟨b, α, hα, hin⟩ := prepare y
  let Y : Tuple := ⟨m, fun j => α • (y j + b),
    fun _ _ he => hy (add_right_cancel (smul_right_injective R3 hα.ne' he)), hin⟩
  obtain ⟨C, hC, hrad⟩ := radial_bound hΔ h₀ hgap Y
  obtain ⟨B, -, hB⟩ := exterior_bound hΔ hn h₀ h₁ x hx
  let r := fun a : R3 => 2 / ‖a‖
  let u := fun a => r a / α
  have hr : Tendsto r (cocompact R3) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop
  have hu : Tendsto u (cocompact R3) (𝓝 0) := by simpa [u] using hr.div_const α
  have hlim : Tendsto (fun a => α^(Δ*m) * B * (u a ^ (Δ - 1/50) * C)) (cocompact R3)
      (𝓝 0) := by
    simpa using ((hu.rpow_const_nhds_zero (sub_pos.mpr hd.1)).mul_const C).const_mul (α^(Δ*m) * B)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ hlim)
  filter_upwards [annulus x b, hr.eventually_le_const zero_lt_one,
    hu.eventually_le_const zero_lt_one, tendsto_norm_cocompact_atTop.eventually_gt_atTop 0]
    with a ha hr₁ hu₁ ha₀
  have hr₀ : 0 < r a := div_pos (by norm_num) ha₀
  have hua : u a ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hr₀ hα, hu₁⟩
  let z := fun i => r a • (x i + (b-a))
  have hz : Function.Injective z := fun _ _ he =>
    hx (add_right_cancel (smul_right_injective R3 hr₀.ne' he))
  let X : Tuple := ⟨n, J ∘ z, J_injective.comp hz, fun i => inverted_inside (ha i)⟩
  have he : J ∘ X.x = z := funext fun i => J_J (z i)
  have hxy := recenter hi hs X Y x y a b hα hua hr₀ (div_mul_cancel₀ _ hα.ne')
    (fun i => J_J _) (fun _ => rfl)
  have hnorm := hB _ ⟨hr₀, hr₁⟩ z ha (fun i j => by
    unfold z
    rw [← smul_sub, add_sub_add_right_eq_sub, norm_smul_of_nonneg hr₀.le])
  have hh := hrad X (u a) hua
  rw [he] at hh
  rw [he] at hxy
  change ‖S (X.n+Y.n) (Fin.append x (fun i => y i + a)) - S X.n x * S Y.n y‖ ≤ _
  rw [hxy, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos
    (Real.rpow_pos_of_pos hr₀ _) (Real.rpow_pos_of_pos hα _))]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  change r a ^ (Δ*n) * α^(Δ*m) *
    (Real.sqrt |S (n+n) (Fin.append z (J ∘ z))| * (u a ^ (Δ-1/50) * C)) ≤ _
  rw [mul_comm (r a ^ (Δ*n)), mul_assoc, ← mul_assoc (r a ^ (Δ*n)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm
    (Real.rpow_nonneg hα.le _)) (mul_nonneg (Real.rpow_nonneg hua.1.le _) hC)

end
end ConformalQFT.Radial
