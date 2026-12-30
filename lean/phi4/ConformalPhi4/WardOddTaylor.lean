import ConformalPhi4.WardOdd

/-! 奇扇区的三阶收缩。δ 是一阶空间近似的标度。 -/

open Finset
namespace ConformalPhi4.Flow.Fld
open Tiling JetK
variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽]
  {L : ℕ} {F : Fld 𝔽 L} {X : Finset Blk} {a : 𝔽 → ℝ}
  {one : 𝔽} {ξ : Fin 3 → 𝔽} {lam δ σ P A : ℝ} {g : 𝔽 → ℝ}

/-- 仿射方向全部扣除时仅用 λδ²，否则也计入一次空间变化 λδ。 -/
lemma Dj_one_reduced (ha : F.Nice X a) (hz : Dj 1 a one = 0)
    (hξ : (∀ ν, Dj 1 a (ξ ν) = 0) ∨ lam*δ ≤ σ) (hr : lam*δ^2 ≤ σ)
    {N : ℝ} (hn : 0 ≤ N) {v : 𝔽} (hd : Dec F X one ξ lam δ N v) :
    ∃ r : 𝔽, Dj 1 a v = Dj 1 a r ∧ ∀ x ∈ X, F.p x r ≤ 2*σ*N := by
  obtain ⟨α,β,r,hv,_,hlin,hrem⟩ := hd
  have hdj : Dj 1 a v = Dj 1 a ((∑ ν, β ν • ξ ν) + r) := by
    rw [hv,Dj_one_add ha,Dj_smul ha (by decide),hz,mul_zero,zero_add]
  have hb (x) (hx : x ∈ X) := (hrem x hx).trans (mul_le_mul_of_nonneg_right hr hn)
  rcases hξ with hξ | hξ
  · have hc : Dj 1 a (∑ ν, β ν • ξ ν) = 0 :=
      Dj_one_sum ha univ _ (fun ν _ => by rw [Dj_smul ha (by decide),hξ,mul_zero])
    rw [Dj_one_add ha,hc,zero_add] at hdj
    refine ⟨r, hdj, fun x hx => ?_⟩
    have := hb x hx
    linarith [apply_nonneg (F.p x) r]
  · refine ⟨_,hdj,fun x hx => ?_⟩
    refine (map_add_le_add _ _ _).trans ?_
    have h₁ := (hlin x hx).trans (mul_le_mul_of_nonneg_right hξ hn)
    linarith only [h₁,hb x hx]

theorem taylor_odd (ha : F.Nice X a) (ho : ∀ φ, a (-φ) = -a φ)
    (hA : 0 ≤ A) (hg0 : ∀ ψ, 0 ≤ g ψ)
    (hg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ψ, g (t • ψ) ≤ g ψ)
    (hJ : ∀ ψ f, (∀ x ∈ X, F.p x f ≤ 1) →
      JetK.J (fun s : ℝ => ((a (ψ + s • f) : ℝ) : ℂ)) 0 ≤ A * g ψ)
    (hl : 0 < lam) (hl1 : lam ≤ 1) (hP : 0 ≤ P)
    (hz : Dj 1 a one = 0) (hξ : (∀ ν, Dj 1 a (ξ ν) = 0) ∨ lam*δ ≤ σ)
    (hr : lam*δ^2 ≤ σ) (hs : lam^3 ≤ σ)
    {φ f : 𝔽} (hφ : ∀ x ∈ X, F.p x φ ≤ lam * P) (hf : ∀ x ∈ X, F.p x f ≤ lam)
    (hφ' : Dec F X one ξ lam δ P φ) (hf' : Dec F X one ξ lam δ 1 f) :
    JetK.J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤ C6 * σ * (1+P)^6 * (A*g φ) := by
  have hσ := (pow_pos hl 3).trans_le hs
  have hG := mul_nonneg hA (hg0 φ)
  have hnn : 0 ≤ 2^18 * σ * (1+P)^6 * (A*g φ) := mul_nonneg (by positivity) hG
  refine taylor_low ha hA hg0 hg hJ (by decide : 3 ≤ 6) hl hl1 hs hP hφ hf ?_
  intro j hj q hq
  interval_cases j
  · rw [Dj_even_of_odd ho (by norm_num),norm_zero]; exact hnn
  · obtain ⟨r,heq,hb⟩ := Dj_one_reduced ha hz hξ hr (show 0 ≤ P+1 by positivity) (hφ'.comb hf' hq)
    have hB (v) (hv : ∀ x ∈ X, F.p x v ≤ 1) :
        JetK.J (fun s : ℝ => ((a (s • v) : ℝ) : ℂ)) 0 ≤ A*g φ := by
      have h := hJ 0 v hv
      simp only [zero_add] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by simpa using hg 0 le_rfl zero_le_one φ) hA)
    rw [heq]
    have hb' := Dj_le ha hB (by decide : 1 ≤ nj) (show 0 < 2*σ*(P+1) by positivity) hb
    rw [pow_one,Nat.factorial_one,Nat.cast_one,one_mul,add_comm P] at hb'
    refine hb'.trans (mul_le_mul_of_nonneg_right ?_ hG)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hσ.le)
      (le_self_pow₀ (le_add_of_nonneg_right hP) (by decide)) (by positivity) (by positivity)
  · rw [Dj_even_of_odd ho (by norm_num),norm_zero]; exact hnn

end ConformalPhi4.Flow.Fld
