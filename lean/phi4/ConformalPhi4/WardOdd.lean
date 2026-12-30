import ConformalPhi4.WardEven

/-! 引理 9.7(c)(d)。奇插入只需扣除一次项。S 取三个方向或空集。 -/
open MeasureTheory Finset
namespace ConformalPhi4.Flow

open Tiling Step JetK Fld
noncomputable section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽]
  {L : ℕ} {F : Fld 𝔽 L} {X : Finset Blk} {y : Blk} {a b W : 𝔽 → ℝ}

namespace Fld

omit [MeasurableSpace 𝔽] in
theorem Dj_even_of_odd (ho : ∀ φ, a (-φ) = -a φ) {j : ℕ} (hj : Even j) (v : 𝔽) :
    Dj j a v = 0 := by
  have h := iteratedDeriv_comp_neg j (fun s : ℝ => ((a (s • v) : ℝ) : ℂ)) 0
  have h' : (fun s : ℝ => ((a (-s • v) : ℝ) : ℂ)) = fun s : ℝ =>
      (-1:ℂ) * (a (s • v) : ℂ) := by
    funext s; rw [neg_smul, ho, Complex.ofReal_neg, neg_one_mul]
  rw [h', neg_zero, hj.neg_one_pow, one_smul, JetN.iter_smul, neg_one_mul] at h
  exact neg_eq_self.mp h

theorem Dj_one_add (ha : F.Nice X a) (v w : 𝔽) :
    Dj 1 a (v+w) = Dj 1 a v + Dj 1 a w := by
  have hp := Dj_pl ha v w (by decide : 1 ≤ nj)
  have h₁ := hp (1,0)
  have h₂ := hp (0,1)
  have h₃ := hp (1,1)
  simp only [pl_apply,one_smul,zero_smul,add_zero,zero_add,iteratedFDeriv_one_apply] at h₁ h₂ h₃
  rw [h₁,h₂,h₃,← map_add]
  simp

theorem Dj_one_sum (ha : F.Nice X a) {ι : Type*} (s : Finset ι) (v : ι → 𝔽)
    (hv : ∀ i ∈ s, Dj 1 a (v i) = 0) : Dj 1 a (∑ i ∈ s, v i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := Dj_one_add ha 0 0
    rw [zero_add] at h
    rw [sum_empty]
    exact add_left_cancel (by rw [add_zero]; exact h.symm : Dj 1 a 0 + Dj 1 a 0 = Dj 1 a 0 + 0)
  | insert i s hi ih =>
    rw [sum_insert hi, Dj_one_add ha, hv i (mem_insert_self _ _), zero_add]
    exact ih fun j hj => hv j (mem_insert_of_mem hj)

end Fld

namespace Frame

def oddCoef (b W : 𝔽 → ℝ) (v : 𝔽) := Dr 1 b v / W 0

def oddPoly (Fr : Frame F y) (S : Finset (Fin 3)) (b W : 𝔽 → ℝ) : 𝔽 →ₗ[ℝ] ℝ :=
  oddCoef b W Fr.one • Fr.e + ∑ ν ∈ S, oddCoef b W (Fr.ξ ν) • Fr.d ν

def oddRest (Fr : Frame F y) (S : Finset (Fin 3)) (b W : 𝔽 → ℝ) (φ : 𝔽) :=
  b φ - Fr.oddPoly S b W φ * W φ

variable {Fr : Frame F y} {S : Finset (Fin 3)}

lemma oddPoly_apply (φ : 𝔽) :
    Fr.oddPoly S b W φ = oddCoef b W Fr.one * Fr.e φ +
      ∑ ν ∈ S, oddCoef b W (Fr.ξ ν) * Fr.d ν φ := by
  simp [oddPoly, LinearMap.sum_apply]

lemma oddRest_nice (hy : y ∈ X) (hb : F.Nice X b) (hW : F.Nice X W) :
    F.Nice X (Fr.oddRest S b W) := by
  have hp : F.Nice X (Fr.oddPoly S b W) := by
    have he : ⇑(Fr.oddPoly S b W) = _ := funext fun φ => oddPoly_apply φ
    rw [he]
    exact ((nice_const X _).mul (nice_e hy)).add (Nice.sum S fun ν _ =>
      (nice_const X _).mul (nice_d hy ν))
  exact hb.sub (hp.mul hW)

lemma oddRest_neg (hb : ∀ φ, b (-φ) = -b φ) (hW : ∀ φ, W (-φ) = W φ) (φ : 𝔽) :
    Fr.oddRest S b W (-φ) = -Fr.oddRest S b W φ := by
  rw [oddRest, oddRest, hb, hW, map_neg]; ring

lemma oddRest_diff (hb : F.Nice X b) (hW : F.Nice X W) (v : 𝔽) :
    Dr 1 (Fr.oddRest S b W) v = Dr 1 b v - Fr.oddPoly S b W v * W 0 := by
  have h₁ := ((hb.lineR v).differentiable (by norm_num [nj]) 0).hasDerivAt
  have h₂ := ((hW.lineR v).differentiable (by norm_num [nj]) 0).hasDerivAt
  have h₃ := h₁.sub (((hasDerivAt_id (0:ℝ)).mul_const (Fr.oddPoly S b W v)).mul h₂)
  have heq : (fun t : ℝ => Fr.oddRest S b W (t • v)) =
      (fun t : ℝ => b (t • v) - t * Fr.oddPoly S b W v * W (t • v)) := by
    funext t; rw [oddRest,map_smul,smul_eq_mul]
  rw [Dr,heq,Dr,iteratedDeriv_one,iteratedDeriv_one]
  simpa only [id, one_mul, zero_smul, zero_mul, add_zero] using! h₃.deriv

theorem oddRest_normalized (hy : y ∈ X) (hb : F.Nice X b) (hW : F.Nice X W) (hz : W 0 ≠ 0) :
    Dj 1 (Fr.oddRest S b W) Fr.one = 0 ∧
      ∀ ν ∈ S, Dj 1 (Fr.oddRest S b W) (Fr.ξ ν) = 0 := by
  have hn := oddRest_nice (Fr := Fr) (S := S) hy hb hW
  have aux (v : 𝔽) (he : Fr.oddPoly S b W v = oddCoef b W v) :
      Dj 1 (Fr.oddRest S b W) v = 0 := by
    rw [Dj_eq hn (by decide), oddRest_diff hb hW,he,oddCoef,div_mul_cancel₀ _ hz,sub_self,
      Complex.ofReal_zero]
  constructor
  · exact aux _ (by simp [oddPoly_apply,Fr.e_one,Fr.d_one])
  · intro ν hν
    apply aux
    simp [oddPoly_apply,Fr.e_ξ,Fr.d_ξ,mul_ite,hν]

theorem oddCoef_linear {b' : 𝔽 → ℝ} (hb : F.Nice X b) (hb' : F.Nice X b') (t : ℝ) (v : 𝔽) :
    oddCoef (fun φ => t*b φ + b' φ) W v = t * oddCoef b W v + oddCoef b' W v := by
  have h₁ := ((hb.lineR v).of_le (by norm_num [nj] : (1 : WithTop ℕ∞) ≤ nj)).contDiffAt (x := 0)
  have h₂ := ((hb'.lineR v).of_le (by norm_num [nj] : (1 : WithTop ℕ∞) ≤ nj)).contDiffAt (x := 0)
  unfold oddCoef Dr
  rw [iteratedDeriv_fun_add (contDiffAt_const.mul h₁) h₂, iteratedDeriv_const_mul_field]
  ring

theorem oddCoef_bound (hb : F.Nice X b) {B : ℝ}
    (hB : ∀ f, (∀ x ∈ X, F.p x f ≤ 1) → JetK.J (fun s : ℝ => ((b (s • f) : ℝ) : ℂ)) 0 ≤ B)
    (hz : 0 < W 0) (hi : (W 0)⁻¹ ≤ 2^8) {v : 𝔽} (hv : ∀ x ∈ X, F.p x v ≤ 15) :
    |oddCoef b W v| ≤ 15 * 2^8 * B := by
  have h := Dr_le hb hB (by decide : 1 ≤ nj) (by norm_num : (0:ℝ)<15) hv
  norm_num at h
  rw [oddCoef,div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr hz)]
  exact (mul_le_mul h hi (inv_pos.mpr hz).le ((abs_nonneg _).trans h)).trans_eq (by ring)

end Frame

theorem Noise.kS_odd [MeasurableAdd₂ 𝔽] [MeasurableNeg 𝔽] {i : ℕ} (N : Noise F i)
    {S : Finset N.C} (hm : Measurable a) (ho : ∀ φ, a (-φ) = -a φ) (φ : 𝔽) :
    kS N S a (-φ) = -kS N S a φ := by
  have h := N.fs_meas S
  have hg : Measurable fun ψ : 𝔽 => a (ψ + φ) := hm.comp (measurable_add_const φ)
  have he (ω) : a (N.fs S ω + -φ) = -a (-N.fs S ω + φ) := by
    rw [← ho]; congr 1; abel
  simp only [kS,he,integral_neg]
  rw [← integral_map (φ := fun ω => -N.fs S ω) h.neg.aemeasurable (f := fun ψ => a (ψ + φ))
    hg.aestronglyMeasurable, N.fs_symm, integral_map h.aemeasurable hg.aestronglyMeasurable]

end
end ConformalPhi4.Flow
