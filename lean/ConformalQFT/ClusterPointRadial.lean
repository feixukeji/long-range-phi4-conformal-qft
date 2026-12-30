import ConformalQFT.RadialContraction

/-! Center the interior state against the vacuum and use the first radial gap. -/

namespace ConformalQFT.Radial.ClusterPoint
open MeasureTheory ConformalPhi4 Filter Topology Set
open scoped InnerProductSpace
noncomputable section

variable {Δ : ℝ} {S : Moments}

private lemma moments_cast {n m : ℕ} (h : n = m) (y : Fin m → R3) :
    S n (y ∘ Fin.cast h) = S m y := by subst n; rfl

private lemma vacuum_left (Δ : ℝ) (S : Moments) (y : Tuple) :
    kernel Δ S empty y = S y.n y.x := by
  have he : (∏ i, ‖empty.x i‖ ^ (-2*Δ)) = 1 := Finset.prod_eq_one fun i _ => Fin.elim0 i
  rw [kernel, he, one_mul, Fin.append_left_nil _ _ (show empty.n = 0 from rfl)]
  exact moments_cast _ _

private lemma vacuum_right (Δ : ℝ) (S : Moments) (x : Tuple) :
    kernel Δ S x empty = normalization Δ x * S x.n (J ∘ x.x) := by
  rw [kernel, Fin.append_right_nil _ _ (show empty.n = 0 from rfl)]
  exact congrArg (normalization Δ x * ·) (moments_cast (S := S) _ _)

private lemma normalization_ge_one (hd : 0 < Δ) (x : Tuple) : 1 ≤ normalization Δ x := by
  exact Finset.one_le_prod fun i _ =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (x.inside i).1 (x.inside i).2.le (by linarith)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : Tuple → H}

private lemma norm_bound (hd : 0 < Δ)
    (hV : ∀ x y, ⟪V x,V y⟫_ℂ = (kernel Δ S x y : ℂ)) (x : Tuple) :
    ‖V x‖ ≤ normalization Δ x *
      Real.sqrt |S (x.n+x.n) (Fin.append (J ∘ x.x) x.x)| := by
  have hw := normalization_ge_one hd x
  have hw₀ := zero_le_one.trans hw
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hV, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  change normalization Δ x * S (x.n+x.n) (Fin.append (J ∘ x.x) x.x) ≤ _
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hw₀).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))

/-- A single inner tuple suffices for every exterior configuration. The
radial normalization of the exterior tuple cancels from the estimate. -/
lemma radial_bound (hd : 0 < Δ) (h₀ : ∀ x, S 0 x = 1) (hgap : Spectrum Δ S) (y : Tuple) :
    ∃ C ≥ (0 : ℝ), ∀ (x : Tuple) (u : ℝ), u ∈ Ioc (0 : ℝ) 1 →
      |u^(Δ*y.n) * S (x.n+y.n) (joined x y u) - S x.n (J ∘ x.x) * S y.n y.x| ≤
        Real.sqrt |S (x.n+x.n) (Fin.append (J ∘ x.x) x.x)| * (u^(Δ - 1/50) * C) := by
  obtain ⟨-, H, _, _, _, V, D, R, F, hR, hgap⟩ := hgap
  have hV := hR.2.1
  let w := V y - S y.n y.x • V empty
  have hw : vacuumOrthogonal (V empty) w := by
    unfold vacuumOrthogonal w
    rw [inner_sub_right, inner_smul_right_eq_smul, hV, hV, vacuum_left, vacuum_left]
    simp only [empty, h₀, Complex.real_smul, Complex.ofReal_one, mul_one, sub_self]
  refine ⟨‖w‖, norm_nonneg _, fun x u hu => ?_⟩
  let t := -Real.log u
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)
  have htu : Real.exp (-t) = u := by rw [show -t = Real.log u by unfold t; ring, Real.exp_log hu.1]
  have hD (z : Tuple) : D t (V z) = shifted Δ V t z := by
    rw [shifted_eq ht]
    exact (hR.2.2.2.2.2.1 _ ht).2.2 _ _
  have he : D t (V empty) = V empty := by
    rw [hD, shifted_eq ht]
    have hsh : shrink empty _ (radius_mem ht) = empty := by
      unfold shrink empty
      congr 1
      funext i
      exact Fin.elim0 i
    rw [hsh, show empty.n = 0 from rfl, Nat.cast_zero, mul_zero, Real.exp_zero, one_smul]
  have hid : ⟪V x, D t w⟫_ℂ =
      ((normalization Δ x * (u^(Δ*y.n) * S (x.n+y.n) (joined x y u) -
        S x.n (J ∘ x.x) * S y.n y.x) : ℝ) : ℂ) := by
    unfold w
    rw [map_sub, (D t).map_smul_of_tower, he, hD,
      inner_sub_right, inner_shifted hV _ _ _ ht, htu, scaled,
      inner_smul_right_eq_smul, hV, vacuum_right, Complex.real_smul]
    push_cast
    ring
  have hg := (hgap t ht w).1 hw
  rw [Real.exp_mul, htu] at hg
  have h := (norm_inner_le_norm (𝕜 := ℂ) (V x) (D t w)).trans
    (mul_le_mul (norm_bound hd hV x) hg (norm_nonneg _) (by
      have := normalization_ge_one hd x
      exact mul_nonneg (zero_le_one.trans this) (Real.sqrt_nonneg _)))
  have hp := zero_lt_one.trans_le (normalization_ge_one hd x)
  rw [hid, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp, mul_assoc (normalization Δ x)] at h
  exact le_of_mul_le_mul_left h hp

end
end ConformalQFT.Radial.ClusterPoint
