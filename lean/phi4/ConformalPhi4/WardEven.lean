import ConformalPhi4.WardConstant
import ConformalPhi4.WardOrbit
import ConformalPhi4.BMSOrbitEst

/-! 引理 9.7(a) 的偶插入。常数项消去后，偶性条件令一次导数为零。 -/

open Finset
namespace ConformalPhi4.Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound
open Classical

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L} {B : Bulk F}
  {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R lam K₀ K₆ M₁ n A : ℝ} {i : ℕ} {X : Finset Blk}
  {w : Finset Blk → 𝔽 → ℝ} {ω : Finset Blk → ℝ}

attribute [local irreducible] Dg

omit [MeasurableAdd₂ 𝔽] [MeasurableNeg 𝔽] in
/-- 只需另外估计 d 阶以下的零场导数，其余的由方向缩放控制。 -/
theorem Fld.taylor_low {a : 𝔽 → ℝ} (ha : F.Nice X a) {g : 𝔽 → ℝ}
    (hA : 0 ≤ A) (hg0 : ∀ ψ, 0 ≤ g ψ)
    (hg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ψ, g (t • ψ) ≤ g ψ)
    (hJ : ∀ ψ f, (∀ x ∈ X, F.p x f ≤ 1) → JetK.J (fun s : ℝ => ((a (ψ + s • f) : ℝ) : ℂ)) 0 ≤ A * g ψ)
    {P σ : ℝ} {d : ℕ} (hd : d ≤ 6) (hl : 0 < lam) (hl1 : lam ≤ 1) (hs : lam^d ≤ σ)
    (hP : 0 ≤ P) {φ f : 𝔽} (hφ : ∀ x ∈ X, F.p x φ ≤ lam * P) (hf : ∀ x ∈ X, F.p x f ≤ lam)
    (hlo : ∀ j < d, ∀ q : ℝ × ℝ, ‖q‖ ≤ 1 →
      ‖Dj j a (pl φ f q)‖ ≤ 2^18 * σ * (1+P)^6 * (A*g φ)) :
    JetK.J (fun s : ℝ => ((a (φ + s • f) : ℝ) : ℂ)) 0 ≤ C6 * σ * (1+P)^6 * (A*g φ) := by
  let N := 1 + P
  have hN : 1 ≤ N := le_add_of_nonneg_right hP
  have hn := zero_lt_one.trans_le hN
  have hσ := (pow_pos hl d).le.trans hs
  have hG := mul_nonneg hA (hg0 φ)
  have hB : ∀ f, (∀ x ∈ X, F.p x f ≤ 1) → JetK.J (fun s : ℝ => ((a (s • f) : ℝ) : ℂ)) 0 ≤ A*g φ := by
    intro v hv
    have h := hJ 0 v hv
    simp only [zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa using hg 0 le_rfl zero_le_one φ) hA)
  have hφ' (x) (hx : x ∈ X) := (hφ x hx).trans (mul_le_mul_of_nonneg_left
    (show P ≤ N from le_add_of_nonneg_left zero_le_one) hl.le)
  have hf' (x) (hx : x ∈ X) := (hf x hx).trans (le_mul_of_one_le_right hl.le hN)
  have hT : ∀ j ≤ 5, ∀ q : ℝ × ℝ, ‖q‖ ≤ 1 →
      ‖Dj j a (pl φ f q)‖ ≤ 2^18 * σ * N^6 * (A*g φ) := by
    intro j hj q hq
    by_cases h : j < d
    · exact hlo j h q hq
    have hp (x) (hx : x ∈ X) : F.p x (pl φ f q) ≤ 2*(lam*N) := by
      rw [pl_apply]
      refine (map_add_le_add _ _ _).trans ?_
      rw [map_smul_eq_mul, map_smul_eq_mul, two_mul]
      exact add_le_add
        ((mul_le_of_le_one_left (apply_nonneg _ _) ((norm_fst_le q).trans hq)).trans (hφ' x hx))
        ((mul_le_of_le_one_left (apply_nonneg _ _) ((norm_snd_le q).trans hq)).trans (hf' x hx))
    have hfac : (j.factorial : ℝ) ≤ 120 := by
      exact_mod_cast (Nat.factorial_le hj : j.factorial ≤ Nat.factorial 5)
    have hl' := (pow_le_pow_of_le_one hl.le hl1 (le_of_not_gt h)).trans hs
    refine (Dj_le ha hB (j := j) (by unfold nj; omega) (by positivity) hp).trans ?_
    rw [mul_pow, mul_pow]
    calc _ ≤ (2:ℝ)^6 * (σ*N^6) * (120 * (A*g φ)) := by
            have : j ≤ 6 := by omega
            exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ one_le_two this)
              (mul_le_mul hl' (pow_le_pow_right₀ hN this) (by positivity) hσ)
              (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_right hfac hG) (mul_nonneg (by positivity) hG) (by positivity)
         _ = (2^6 * 120) * (σ*N^6*(A*g φ)) := by ring
         _ ≤ 2^18 * (σ*N^6*(A*g φ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by positivity) hG)
         _ = _ := by ring
  refine (taylor_core ha hA hg0 hg hJ (by positivity : 0 < lam*N) hφ' hf'
    (mul_nonneg (by positivity) hG) hT).trans ?_
  have h6 := (pow_le_pow_of_le_one hl.le hl1 hd).trans hs
  have ht : (2 * (lam*N)) ^ 6 ≤ 6^6 * σ * N^6 := by
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) h6 (by positivity) (by positivity))
      (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht hG))
    (by positivity)).trans_eq ?_
  unfold C6 N
  ring

namespace Bulk

/-- 偶插入的一项。 -/
theorem GX_even_bd (h : Levels L Om) (hE : B.Est κ₀ cP R) (hT : B.EstT lam K₀)
    (h6 : B.Est6 K₆) (hX : X ⊆ mg L Om i) (h8 : X.card ≤ 8) (hc : Conn (Tch L) X)
    (hw : F.Bd X (w X) A) (hA : 0 ≤ A) (hev : ∀ ψ, w X (-ψ) = w X ψ)
    (h10 : ∀ l ∈ X.image (up (L := L)), ∀ φ f, (∀ z ∈ X.image (up (L := L)), F.p z f ≤ 1) →
      JetK.J (fun s : ℝ => ((Real.exp (-∑ x ∈ kids L (X.image (up (L := L))) \ X,
        B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 * (1+F.p l φ)^10 ≤
      K₆ * Real.exp (∑ z ∈ X.image (up (L := L)), F.Q z φ / 2)) :
    F.Bd (X.image (up (L := L))) (B.GX Om i w X) (2^33 * C6 * K₆ * lam^2 * A) := by
  set Z := X.image (up (L := L)) with hZ
  have hZa := up_act h i hX
  have hZl : ∀ l ∈ Z, l.lev = i + 1 := fun l hl => (mem_act.1 (hZa hl)).1
  have hXk : X ⊆ kids L Z := fun x hx => (mem_kids h.odd hZl).2 (mem_image_of_mem _ hx)
  have hZ8 : Z.card ≤ 8 := card_image_le.trans h8
  have hZp : IsPoly L (i + 1) Z :=
    ⟨conn_image (q := up (L := L)) (fun x y hxy => tch_mono (sub_up h.odd x) (sub_up h.odd y) hxy) hc, hZl⟩
  obtain ⟨n1, n0, hJ⟩ := J1_bd hE hT hX h8 hw hA
  obtain ⟨c0, c1⟩ := prod_E0_inv hE hZ8
  have hup : ∀ {a : 𝔽 → ℝ} {Y : Finset Blk}, Y ⊆ kids L Z → F.Nice Y a → F.Nice Z a := by
    intro a Y hY ha
    refine ⟨fun φ ψ hφ => ha.loc φ ψ fun x hx => ?_, ha.meas, ha.sm⟩
    exact le_antisymm ((F.p_up x _).trans (hφ _ ((mem_kids h.odd hZl).1 (hY hx))).le)
      (apply_nonneg _ _)
  have n2 : F.Nice Z fun φ => Real.exp (-∑ x ∈ kids L Z \ X, B.Vt x φ) :=
    hup sdiff_subset (Nice.sum _ fun x hx => (B.nice_Vt x).mono (singleton_subset_iff.2 hx)).neg.exp
  refine ⟨(nice_const _ _).mul ((hup hXk n1).mul n2), fun φ f hf => ?_⟩
  obtain ⟨l₀, hl₀, hmax⟩ := exists_max_image Z (fun l => F.p l φ) hZp.1.1
  have hq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ φ, ∑ l ∈ Z, F.Q l (t • φ) / 2 ≤ ∑ l ∈ Z, F.Q l φ / 2 := by
    intro t ht0 ht1 φ
    refine sum_le_sum fun l _ => ?_
    have h1 := (F.Q_cvx l).2 (Set.mem_univ φ) (Set.mem_univ (0 : 𝔽)) ht0 (by linarith : 0 ≤ 1 - t)
      (by ring)
    rw [smul_zero, add_zero, hT.Q0, smul_zero, add_zero, smul_eq_mul] at h1
    have h2 := F.Q_nonneg l φ
    have h3 : t * F.Q l φ ≤ F.Q l φ := mul_le_of_le_one_left h2 ht1
    linarith
  have hj1 (ψ) : B.J1 Om i w X (-ψ) = B.J1 Om i w X ψ := by
    unfold J1
    rw [(B.N i).kS_even hw.1.meas hev]
    simp_rw [h6.even]
  have hp := apply_nonneg (F.p l₀) φ
  have hl := hT.lam_pos
  have hT1 := Fld.taylor_low n1 (A := 2 ^ 25 * A)
    (g := fun ψ => Real.exp (∑ l ∈ Z, F.Q l ψ / 2)) (by positivity) (fun _ => (Real.exp_pos _).le)
    (fun t ht0 ht1 ψ => Real.exp_le_exp.mpr (hq t ht0 ht1 ψ)) hJ (d := 2) (by decide)
    hT.lam_pos hT.lam_le le_rfl hp (φ := φ) (f := f)
    (fun x hx => (hT.scale x φ).trans (mul_le_mul_of_nonneg_left
      (hmax _ (mem_image_of_mem _ hx)) hl.le))
    (fun x hx => (hT.scale x f).trans (mul_le_of_le_one_right hl.le
      (hf _ (mem_image_of_mem _ hx)))) (by
        intro j hj q _
        have hj0 : Dj j (B.J1 Om i w X) (pl φ f q) = 0 := by
          interval_cases j
          · simp [Dj,n0]
          · exact Dj_odd hj1 (by decide) _
        rw [hj0, norm_zero]
        positivity)
  have hT2 := h10 l₀ hl₀ φ f hf
  set e := Real.exp (∑ l ∈ Z, F.Q l φ / 2) with he
  have he2 : e * e = ∏ l ∈ Z, F.G l φ := by
    rw [he, ← Real.exp_add, ← sum_add_distrib, Real.exp_sum]
    exact prod_congr rfl fun l _ => by rw [G]; congr 1; ring
  set J₂ := JetK.J (fun s : ℝ => ((Real.exp (-∑ x ∈ kids L Z \ X, B.Vt x (φ + s • f)) : ℝ) : ℂ)) 0 with hJ₂
  have hJ20 : 0 ≤ J₂ := J_nonneg _ _
  have h1 := J_mul_le (n1.d2 φ f 0) (n2.d2 φ f 0)
  have h2 := J_smul_le (((∏ l ∈ Z, Real.exp (B.E0 l))⁻¹ : ℝ) : ℂ) ((n1.d2 φ f 0).mul (n2.d2 φ f 0))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0] at h2
  simp only [GX, Complex.ofReal_mul]
  have hC : 0 ≤ C6 := by unfold C6; positivity
  have he0 : 0 < e := Real.exp_pos _
  have hp' : 1 ≤ 1 + F.p l₀ φ := le_add_of_nonneg_right hp
  have hJ2 : J₂ * (1+F.p l₀ φ)^6 ≤ K₆ * e :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp' (by decide : 6 ≤ 10)) hJ20).trans hT2
  calc _ ≤ _ := h2
    _ ≤ 2^8 * ((C6 * lam^2 * (1+F.p l₀ φ)^6 * (2^25*A*e)) * J₂) :=
        mul_le_mul c1 (h1.trans (mul_le_mul_of_nonneg_right hT1 hJ20)) (J_nonneg _ _) (by norm_num)
    _ = 2^33 * C6 * lam^2 * A * e * (J₂ * (1+F.p l₀ φ)^6) := by ring
    _ ≤ 2^33 * C6 * lam^2 * A * e * (K₆ * e) := mul_le_mul_of_nonneg_left hJ2 (by positivity)
    _ = _ := by rw [← he2]; ring

end Bulk
end ConformalPhi4.Flow

