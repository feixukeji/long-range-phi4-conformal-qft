import ConformalPhi4.UV.Coupling.Coefficients
import ConformalPhi4.WardDistance

/-! 对任意根，大小至多 n 的聚合物都落在边长 4n+1 的盒中。
只需一个聚合物上的大场估计。星范数从大场估计在零场处读出。 -/
open Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

lemma window_card {L n : ℕ} (hL : 0 < L) (x : Blk) (S : Finset (Finset Blk))
    (hs : ∀ X ∈ S, IsPoly L 1 X ∧ x ∈ X ∧ X.card ≤ n) :
    S.card ≤ 2^(2*(2*n)+1)^3 := by
  have hh : S ⊆ ((Tiling.box x.pos (2*n)).image (Blk.mk 1)).powerset := by
    intro X hx
    obtain ⟨hp,hm,hc⟩ := hs X hx
    refine mem_powerset.mpr fun y hy => ?_
    rw [show y = ⟨1,y.pos⟩ from Blk.ext (hp.2 y hy) rfl]
    refine mem_image_of_mem _ (Tiling.mem_box.mpr fun i => ?_)
    have h : |(y.pos i:ℝ) - x.pos i| ≤ 2*n := (polymer_diameter hL hp hy hm i).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) zero_le_two)
    exact_mod_cast h
  refine (card_le_card hh).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (card_image_le.trans (Tiling.card_box ..).le)

lemma window_norm {L n : ℕ} (hL : 0 < L) {u : Finset Blk → ℝ≥0∞} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ X, IsPoly L 1 X → X.card ≤ n → u X ≤ ENNReal.ofReal δ) :
    polymerNorm L 1 0 (upto n u) ≤
      ENNReal.ofReal ((↑(2^(2*(2*n)+1)^3:ℕ):ℝ) * ((L:ℝ)^(5*n)*δ)) := by
  refine iSup_le fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let T := S.filter (fun X => X.val.card ≤ n)
  have ht : T.card ≤ 2^(2*(2*n)+1)^3 := by
    rw [← card_image_of_injective T Subtype.val_injective]
    apply window_card hL x.val
    intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨Y.property.1,Y.property.2,(mem_filter.mp hy).2⟩
  have hu : (T.card:ℝ) ≤ (↑(2^(2*(2*n)+1)^3:ℕ):ℝ) := by exact_mod_cast ht
  simp only [upto,mul_ite,mul_zero,← sum_filter]
  refine le_trans (b := ∑ _X ∈ T, ENNReal.ofReal ((L:ℝ)^(5*n)*δ))
    (sum_le_sum fun X hx => ?_) ?_
  · have hn := (mem_filter.mp hx).2
    have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
    refine (mul_le_mul_of_nonneg_left (h X.val X.property.1 hn) zero_le).trans ?_
    rw [polymerWeight,zero_mul,Real.rpow_zero,one_mul,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hl (Nat.mul_le_mul_left 5 hn)) hd)
  rw [sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ (↑(2^(2*(2*n)+1)^3:ℕ):ℝ))]
  exact mul_le_mul_of_nonneg_right (by simpa using ENNReal.ofReal_le_ofReal hu) zero_le

def SmallEach (L : ℕ) (u : ℕ → Finset Blk → ℝ≥0∞) :=
  ∀ n : ℕ, ∀ δ > (0:ℝ), ∀ᶠ k in atTop,
    ∀ X : Finset Blk, IsPoly L 1 X → X.card ≤ n → u k X ≤ ENNReal.ofReal δ

theorem SmallEach.localSmall {L : ℕ} (hL : 0 < L) {u : ℕ → Finset Blk → ℝ≥0∞}
    (h : SmallEach L u) : LocalSmall L u := by
  intro n δ hd
  let c := (↑(2^(2*(2*n)+1)^3:ℕ):ℝ) * (L:ℝ)^(5*n)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [h n _ (div_pos hd hc)] with k hk
  refine (window_norm hL (div_pos hd hc).le hk).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hc.ne']

lemma zero_le_full {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (f : BMS.Field σ hσ X → ℂ)
    {t h : ℝ} (ht : 0 ≤ t) (hr : t ≤ h) (κ : ℝ) :
    zeroFieldNorm t f ≤ fieldNorm h κ f := by
  have hz : largeReg κ (0 : BMS.Field σ hσ X) = 1 := by simp [largeReg,gradientEnergy]
  have hb := fieldJet_le_fieldNorm_mul h κ f 0
  rw [hz,ENNReal.ofReal_one,mul_one] at hb
  refine le_trans ?_ hb
  unfold zeroFieldNorm fieldJet activityJet
  refine sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ ht hr j) (by positivity))) zero_le

end
end ConformalPhi4.Flow.FC.UV.Bulk

namespace ConformalPhi4.Flow.FC.UV
open BMS Tiling
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
    {D : DCutoff} {t : ℝ → ℝ}

open ConformalPhi4.Flow.FC.UV.Bulk in
def PolymerComparison (D : DCutoff) (t : ℝ → ℝ) (P : Plan N) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ O : Orbit P ε, O.S.D.g = t ε • D.bump → O.Ten →
    ∀ (ht : 0 < t ε) (A : (bump D (t ε) ht).Dynamics P ε)
      (he : A.S.rg = O.S.rg), let J := Transport.shell he A.J
      SmallEach P.L (fun k X => fieldNorm O.S.rg.h P.κ
        (rem O (O.J k) k X - rem O J k X))

theorem PolymerComparison.finite (h : PolymerComparison D t P) (hp : ComparisonPlan P) :
    FiniteBulk D t P := by
  filter_upwards [h,Coupling.second hp,Volume.room_uniform hp.medium]
    with ε hε h₂ hr O hg ht ha A he
  have hj := reference_reindex ha hg A he
  have hs := hε O hg ht ha A he
  refine ⟨Coupling.readouts (h₂ O) hj hg,hs.localSmall P.odd.pos,?_⟩
  have hb : O.S.rg.t ≤ O.S.rg.h := by
    rw [← he]; exact (hr _ A).radii
  apply Bulk.SmallEach.localSmall P.odd.pos
  intro n δ hd
  filter_upwards [hs n δ hd] with k hk X hx hn
  have h₀ : 0 ≤ O.S.rg.t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact (Bulk.zero_le_full _ h₀ hb P.κ).trans (hk _ hx hn)

end
end ConformalPhi4.Flow.FC.UV
