import ConformalPhi4.WardOddStep

/-! 奇插入的 h 界，中心块上的加权和。 -/
open Finset
namespace ConformalPhi4.Flow
open Tiling Step JetK Fld Cluster ConformalPhi4.Lattice Bulk Classical
attribute [local irreducible] Dg

namespace Bulk

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L} {B : Bulk F}
  {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R lam K₀ K₆ δ M₁ n σ : ℝ} {i : ℕ} {w : Finset Blk → 𝔽 → ℝ} {ω : Finset Blk → ℝ}
  {Fr : Frame F (yv L Om x₀ i)} {S : Finset (Fin 3)}

theorem odd_weighted (h : Levels L Om) (hE : B.Est κ₀ cP R) (hT : B.EstT lam K₀) (h6 : B.Est6 K₆)
    (hcP : 0 ≤ cP) (hM : (Real.exp 4 * 2 ^ Dg L) ^ 217 ≤ M₁)
    (hδ : 0 < δ) (hξ : S = univ ∨ lam*δ ≤ σ) (hr : lam*δ^2 ≤ σ)
    (hs : lam^3 ≤ σ) (hw : InsF F Om x₀ M₁ i w ω n)
    (ho : ∀ X φ, w X (-φ) = -w X φ) (hy : yv L Om x₀ i ∈ mg L Om i)
    (hmid : ∀ k, (yv L Om x₀ i).pos k = L * (up (L := L) (yv L Om x₀ i)).pos k)
    (hS : ∀ x ∈ kids L {up (L := L) (yv L Om x₀ i)}, (∀ k, |x.pos k - (yv L Om x₀ i).pos k| ≤ 14) →
      Fr.Sc {x} (up (L := L) (yv L Om x₀ i)) lam δ) :
    localBound F Om x₀ M₁ (i+1) (B.LL0 Om V0 x₀ i w - B.oddPart Om x₀ Fr S i w)
      ((C97 * K₆ * σ + θw (2 ^ Dg L) M₁) * n) := by
  have hSX : ∀ X ∈ Sg L Om x₀ i, Fr.Sc X (up (L := L) (yv L Om x₀ i)) lam δ := fun X hX => by
    obtain ⟨_, h4, h5, h8, h7⟩ := mem_filter.1 hX
    have hs : ∀ x ∈ X, Fr.Sc {x} (up (L := L) (yv L Om x₀ i)) lam δ := fun x hx => by
      refine hS x ?_ fun k => small_near h.odd.pos h7 h8 (fun x hx => (mem_mg.1 (h5 hx)).1) h4 hx k
      refine (mem_kids h.odd (i := i) fun l hl => ?_).2 (mem_singleton.2
        (up_mid h.odd h.large (fun x hx => (mem_mg.1 (h5 hx)).1) h7 h8 h4 hmid hx))
      rw [mem_singleton.1 hl]; simp [up, (mem_mg.1 hy).1]
    exact ⟨fun x hx => (hs x hx).one_le x (mem_singleton_self x),
      fun x hx => (hs x hx).ξ_le x (mem_singleton_self x), (hs _ h4).e_sc,
      fun x hx => (hs x hx).d_sc x (mem_singleton_self x),
      fun x hx => (hs x hx).r_sc x (mem_singleton_self x)⟩
  let l := up (L := L) (yv L Om x₀ i)
  have hσ := (pow_pos hT.lam_pos 3).le.trans hs
  have hc := mul_nonneg (mul_nonneg C97_nonneg h6.K₆_nonneg) hσ
  have h1 := main_sum (V0 := V0) h hE hcP (u := 1) le_rfl (by simpa using hM) hw hy
    (fun _ _ => Or.inl rfl) (fun X _ => B.oddGX Om Fr S i w l X) hc
    (fun X hx => by
      obtain ⟨hp,hxy,hx',h8,_⟩ := mem_filter.1 hx
      rw [Sg_up h hmid hx]
      exact oddGX_bd h hE hT h6 hδ hξ hr hs hxy hx' (Sg_up h hmid hx) h8
        (hSX X hx) (hw.bd X hp hxy) (ho X) (hw.num.nonneg X))
  simp only [one_pow,one_mul] at h1
  convert h1 using 1
  funext Z φ
  rw [Pi.sub_apply,Pi.sub_apply,LL0_split hw.conn,oddPart,add_sub_right_comm]
  congr 1
  split_ifs with hZ
  · subst Z
    rw [filter_true_of_mem fun X hX => Sg_up h hmid hX,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun X hx => ?_
    rw [tX_good_odd (Fr := Fr) (S := S) h (mem_filter.1 hx).2.2.1 (Sg_up h hmid hx),add_sub_cancel_left]
  · rw [filter_eq_empty_iff.2 fun X hX he => hZ (he.symm.trans (Sg_up h hmid hX)),sub_zero,sum_empty,sum_empty]

end Bulk

namespace FC

variable {P : CPar} {L : ℕ} {hL : Odd L} {B : Bulk (fld P L hL)}
  {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → Sm → ℝ} {x₀ : Blk} {κ₀ cP R K₀ K₆ M₁ n : ℝ} {i : ℕ}
  {w : Finset Blk → Sm → ℝ} {ω : Finset Blk → ℝ}

theorem lemma_9_7_c_sm (h : Levels L Om) (hE : B.Est κ₀ cP R)
    (hT : B.EstT ((L : ℝ) ^ P.dφ)⁻¹ K₀) (h6 : B.Est6 K₆) (hcP : 0 ≤ cP) (hd : P.dφ ≤ 1)
    (hM : (Real.exp 4 * 2 ^ Dg L) ^ 217 ≤ M₁)
    (hw : InsF (fld P L hL) Om x₀ M₁ i w ω n) (ho : ∀ X φ, w X (-φ) = -w X φ)
    (hy : yv L Om x₀ i ∈ mg L Om i) (hy0 : (yv L Om x₀ i).pos = 0) :
    let Fr := frm P L hL (yv L Om x₀ i)
    localBound (fld P L hL) Om x₀ M₁ (i+1) (B.LL0 Om V0 x₀ i w - B.oddPart Om x₀ Fr univ i w)
      ((C97 * K₆ * (2025 * (((L:ℝ)^P.dφ)⁻¹)^3) + θw (2 ^ Dg L) M₁) * n) := by
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL.pos
  have h₀ := zero_lt_one.trans_le h₁
  have hmid := mid_zero hL.pos hy0
  let a := ((L:ℝ)^P.dφ)⁻¹
  have ha : 0 < a := hT.lam_pos
  have hb : (L:ℝ)⁻¹ ≤ a :=
    inv_anti₀ (Real.rpow_pos_of_pos h₀ _) ((Real.rpow_le_rpow_of_exponent_le h₁ hd).trans_eq
      (Real.rpow_one _))
  refine odd_weighted h hE hT h6 hcP hM (δ := 45/(L:ℝ)) (by positivity) (Or.inl rfl)
    ?_ (le_mul_of_one_le_left (pow_pos ha 3).le (by norm_num)) hw ho hy hmid
    (fun x hx hd => frm_sc P L hL hmid hx hd)
  calc a * (45 / (L:ℝ))^2 = a * (45 * (L:ℝ)⁻¹)^2 := by rw [div_eq_mul_inv]
       _ ≤ a * (45*a)^2 := by gcongr
       _ = 2025*a^3 := by ring

theorem lemma_9_7_d_center_sm (h : Levels L Om) (hE : B.Est κ₀ cP R)
    (hT : B.EstT ((L : ℝ) ^ P.dφ)⁻¹ K₀) (h6 : B.Est6 K₆) (hcP : 0 ≤ cP) (hd : 1/2 ≤ P.dφ)
    (hM : (Real.exp 4 * 2 ^ Dg L) ^ 217 ≤ M₁)
    (hw : InsF (fld P L hL) Om x₀ M₁ i w ω n) (ho : ∀ X φ, w X (-φ) = -w X φ)
    (hy : yv L Om x₀ i ∈ mg L Om i) (hy0 : (yv L Om x₀ i).pos = 0) :
    let Fr := frm P L hL (yv L Om x₀ i)
    localBound (fld P L hL) Om x₀ M₁ (i+1) (B.LL0 Om V0 x₀ i w - B.oddPart Om x₀ Fr ∅ i w)
      ((C97 * K₆ * (((L:ℝ)^P.dφ)⁻¹ * (45/L)) + θw (2 ^ Dg L) M₁) * n) := by
  have h₀ : (0:ℝ) < L := by exact_mod_cast hL.pos
  have hmid := mid_zero hL.pos hy0
  obtain ⟨h₂,h₃⟩ := lam_le_delta (P := P) h.large hd
  refine odd_weighted h hE hT h6 hcP hM (δ := 45/(L:ℝ)) (by positivity) (Or.inr le_rfl)
    ?_ ?_ hw ho hy hmid (fun x hx hd => frm_sc P L hL hmid hx hd)
  · exact mul_le_mul_of_nonneg_left (by nlinarith [div_pos (by norm_num : (0:ℝ)<45) h₀]) hT.lam_pos.le
  · rw [show (3:ℕ) = 2+1 from rfl, pow_succ']
    exact mul_le_mul_of_nonneg_left h₂ hT.lam_pos.le

end FC
end ConformalPhi4.Flow
