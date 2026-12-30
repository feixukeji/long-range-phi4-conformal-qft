import ConformalQFT.RadialDefinitions

/-! From decay of diagonal matrix coefficients on a time lattice to the
sharp norm bound for all nonnegative times. -/

namespace ConformalQFT.Radial
open Set Filter Topology
open scoped InnerProductSpace

/-- Taking a supremum in the doubling inequality eliminates the initial
bound. The argument also applies when `c = 0`. -/
private lemma sharpen_doubling (f : ℝ → ℝ) {M c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ s ≥ 0, f s ^ 2 ≤ M)
    (hd : ∀ s ≥ 0, f s ^ 2 ≤ c * f (s+s)) :
    ∀ s ≥ 0, f s ≤ c := by
  let S := f '' Ici 0
  have hS : BddAbove S := by
    refine ⟨Real.sqrt M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Real.le_sqrt_of_sq_le (hb s hs)
  have hle (s : ℝ) (hs : 0 ≤ s) : f s ≤ sSup S := le_csSup hS ⟨s, hs, rfl⟩
  have hsup : sSup S ≤ Real.sqrt (c * sSup S) := by
    refine csSup_le ⟨f 0, 0, self_mem_Ici, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact Real.le_sqrt_of_sq_le ((hd s hs).trans
      (mul_le_mul_of_nonneg_left (hle _ (add_nonneg hs hs)) hc))
  have h : sSup S ≤ c := by
    by_contra! hgt
    have hpos := hc.trans_lt hgt
    have hsq := pow_le_pow_left₀ hpos.le hsup 2
    rw [Real.sq_sqrt (mul_nonneg hc hpos.le), sq] at hsq
    exact (mul_lt_mul_of_pos_right hgt hpos).not_ge hsq
  exact fun s hs => (hle s hs).trans h

/-- For a fixed exponent, a lattice estimate with an arbitrary prefactor
implies a continuous-time estimate with prefactor `‖v‖`. -/
private lemma gap_at_exponent {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D : ℝ → H →L[ℂ] H)
    (hsa : ∀ t ≥ 0, IsSelfAdjoint (D t)) (hb : ∀ t ≥ 0, ‖D t‖ ≤ 1)
    (hadd : ∀ t ≥ 0, ∀ u ≥ 0, ∀ v, D (t+u) v = D t (D u v))
    (v : H) {τ β C : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hC : 0 < C)
    (hdec : ∀ k : ℕ, ‖⟪v,D (k*τ) v⟫_ℂ‖ ≤ C * Real.exp (-(k*τ)*β)) :
    ∀ t ≥ 0, ‖D t v‖ ≤ Real.exp (-t*β) * ‖v‖ := by
  have double (s : ℝ) (hs : 0 ≤ s) : ‖D s v‖ ^ 2 = ‖⟪v,D (s+s) v⟫_ℂ‖ := by
    rw [hadd s hs s hs, ← ContinuousLinearMap.adjoint_inner_left,
      (hsa s hs).adjoint_eq, inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, abs_norm]
  let f (s : ℝ) := Real.exp (s*β) * ‖D s v‖
  have hd (s : ℝ) (hs : 0 ≤ s) : f s ^ 2 ≤ ‖v‖ * f (s+s) := by
    unfold f
    rw [mul_pow, double s hs, add_mul, Real.exp_add, ← sq, mul_left_comm ‖v‖]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (sq_nonneg _)
  have hbound (s : ℝ) (hs : 0 ≤ s) : f s ^ 2 ≤ C * Real.exp (τ*β) := by
    let k := ⌊2*s / τ⌋₊
    have hk : k*τ ≤ 2*s := (le_div_iff₀ hτ).mp (Nat.floor_le (by positivity))
    have hk' : 2*s < (k+1 : ℝ)*τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)
    let u := k*τ/2
    have hu : 0 ≤ u := by unfold u; positivity
    have hsu : 0 ≤ s-u := by unfold u; linarith
    have hmono : ‖D s v‖ ≤ ‖D u v‖ := by
      have he := hadd (s-u) hsu u hu v
      rw [sub_add_cancel] at he
      rw [he]
      exact ((D (s-u)).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hb _ hsu))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmono 2
    rw [double u hu, show u + u = k*τ by unfold u; ring] at hsq
    unfold f
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (hsq.trans (hdec k)) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    linarith [mul_lt_mul_of_pos_right hk' hβ]
  intro t ht
  have h := sharpen_doubling f (norm_nonneg v) hbound hd t ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Real.exp_pos (-t*β)).le)
  unfold f
  rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- Lattice decay on `A` at every smaller positive exponent gives the endpoint
semigroup bound on its closure. Continuity in time is not required. -/
theorem gap_of_dense {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : ℝ → H →L[ℂ] H) (hsa : ∀ t ≥ 0, IsSelfAdjoint (D t)) (hb : ∀ t ≥ 0, ‖D t‖ ≤ 1)
    (hadd : ∀ t ≥ 0, ∀ u ≥ 0, ∀ v, D (t+u) v = D t (D u v))
    (A : Set H) {τ γ : ℝ} (ht : 0 < τ) (hg : 0 < γ)
    (hdec : ∀ v ∈ A, ∀ β ∈ Ioo (0:ℝ) γ, ∃ C > (0:ℝ), ∀ k : ℕ,
      ‖⟪v,D (k*τ) v⟫_ℂ‖ ≤ C * Real.exp (-(k*τ)*β)) :
    ∀ v ∈ closure A, ∀ t ≥ 0, ‖D t v‖ ≤ Real.exp (-t*γ) * ‖v‖ := by
  intro v hv t htime
  have hclosed : IsClosed {w : H | ‖D t w‖ ≤ Real.exp (-t*γ) * ‖w‖} :=
    isClosed_le (D t).continuous.norm (continuous_const.mul continuous_norm)
  refine hclosed.closure_subset_iff.mpr ?_ hv
  intro w hw
  have hβ : IsClosed {β : ℝ | ‖D t w‖ ≤ Real.exp (-t*β) * ‖w‖} :=
    isClosed_le continuous_const (by fun_prop)
  have hend : γ ∈ closure (Ioo (0 : ℝ) γ) := by
    rw [closure_Ioo hg.ne]
    exact ⟨hg.le, le_rfl⟩
  refine hβ.closure_subset_iff.mpr ?_ hend
  intro β hβ'
  obtain ⟨C, hC, h⟩ := hdec w hw β hβ'
  exact gap_at_exponent D hsa hb hadd w ht hβ'.1 hC h t htime

end ConformalQFT.Radial
