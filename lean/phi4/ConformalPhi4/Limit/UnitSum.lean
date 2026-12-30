import ConformalPhi4.Limit.Region
import ConformalPhi4.WardLayerHyp
import ConformalPhi4.InsUnit

/-! §3 的单位展开。固定 B 时对任意大小的聚合物求和，
常数只依赖 B 的块数、L 和逐根范数。 -/
open Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Tiling BMS Volume Polymer Ins Cluster Classical Extraction

variable {L : ℕ} {B X : Finset Blk} {k : Finset Blk → ℝ} {β : ℝ}

def collections (L : ℕ) (B X : Finset Blk) :=
  (fat (Tch L) X B).filter fun a => B ∪ U a = X

def unitCost (L : ℕ) (B : Finset Blk) (β : ℝ) :=
  ((L:ℝ)^5)^B.card * 2^B.card * Real.exp (B.card * (27 * β))

lemma near_sum (hL : 1 ≤ L) (hk : ∀ X, 0 ≤ k X)
    (hz : ∀ X, ¬ Conn (Tch L) X → k X = 0) (hβ : 0 ≤ β)
    (hn : polymerNorm L 0 0 (fun X => ENNReal.ofReal |k X|) ≤ ENNReal.ofReal β)
    {Λ : Finset Blk} (hΛ : Layer Λ) (hb : B ⊆ Λ) :
    ∑ Y ∈ Λ.powerset.filter (fun Y => ¬ Apart (Tch L) B Y),
      ((L:ℝ)^5)^Y.card * k Y ≤ B.card * (27 * β) := by
  let g := fun Y : Finset Blk => ((L:ℝ)^5)^Y.card * k Y
  have hg (Y) : 0 ≤ g Y := mul_nonneg (by positivity) (hk _)
  let s := fun x => Λ.powerset.filter fun Y => x ∈ Y
  have hp (x) (hx : x ∈ Λ) : ∑ Y ∈ s x, g Y ≤ β := by
    simpa only [s,g,abs_of_nonneg (hk _)] using finite_pinned hβ hn hΛ hz hx
  let t := fun z => (Λ.filter (Tch L z)).biUnion s
  have hsub : Λ.powerset.filter (fun Y => ¬ Apart (Tch L) B Y) ⊆ B.biUnion t := by
    intro Y hy
    obtain ⟨he,ha⟩ := mem_filter.mp hy
    unfold Apart at ha
    push Not at ha
    obtain ⟨z,hz,x,hx,hzx⟩ := ha
    exact mem_biUnion.mpr ⟨z,hz,mem_biUnion.mpr ⟨x,
      mem_filter.mpr ⟨mem_powerset.mp he hx,hzx⟩,mem_filter.mpr ⟨he,hx⟩⟩⟩
  have ht (z) (hz : z ∈ B) : ∑ Y ∈ t z, g Y ≤ 27 * β := by
    refine (sum_biUnion_le' hg _ _).trans ((sum_le_sum
      fun x hx => hp x (mem_filter.mp hx).1).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast uniform_degree hL hΛ z (hb hz)) hβ
  refine (sum_le_sum_of_subset_of_nonneg hsub fun Y _ _ => hg Y).trans ?_
  exact (sum_biUnion_le' hg _ _).trans ((sum_le_sum ht).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem unit_sum (hL : 1 ≤ L) (hB : Layer B) (hk : ∀ X, 0 ≤ k X)
    (hz : ∀ X, ¬ Conn (Tch L) X → k X = 0) (hβ : 0 ≤ β)
    (hn : polymerNorm L 0 0 (fun X => ENNReal.ofReal |k X|) ≤ ENNReal.ofReal β)
    (S : Finset (Finset Blk)) (hS : ∀ X ∈ S, Layer X) :
    ∑ X ∈ S, ((L:ℝ)^5)^X.card *
      (∑ a ∈ collections L B X, (2:ℝ)^B.card * ∏ Y ∈ a, k Y) ≤ unitCost L B β := by
  let Λ := B ∪ S.biUnion id
  have hΛ : Layer Λ := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact hB _ hz
    obtain ⟨X,hX,hz⟩ := mem_biUnion.mp hz
    exact hS X hX z hz
  let T := Λ.powerset.filter fun Y => ¬ Apart (Tch L) B Y
  let w := (L:ℝ)^5
  let g := fun Y : Finset Blk => w^Y.card * k Y
  have hw : 1 ≤ w := one_le_pow₀ (by exact_mod_cast hL : 1 ≤ (L:ℝ))
  have hg (Y) : 0 ≤ g Y := mul_nonneg (pow_nonneg (zero_le_one.trans hw) _) (hk _)
  have hprod : ∑ a ∈ T.powerset, ∏ Y ∈ a, g Y ≤ Real.exp (B.card * (27 * β)) := by
    rw [← prod_one_add]
    refine le_trans ?_ (Real.exp_le_exp.mpr (near_sum hL hk hz hβ hn hΛ subset_union_left))
    rw [Real.exp_sum]
    exact prod_le_prod (fun Y _ => add_nonneg zero_le_one (hg Y))
      (fun Y _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  let C := w^B.card * 2^B.card
  have hc : 0 ≤ C := by unfold C w; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod hc)
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_sigma']
  refine sum_le_of_injOn (fun p => p.2) (fun a _ =>
    mul_nonneg hc (prod_nonneg fun Y _ => hg Y)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hx,hf⟩ := mem_sigma.mp hp
    obtain ⟨ha,ht⟩ := mem_filter.mp (mem_filter.mp hf).1
    exact mem_powerset.mpr fun Y hY => mem_filter.mpr ⟨mem_powerset.mpr fun z hz =>
      mem_union_right _ (mem_biUnion.mpr ⟨p.1,hx,(mem_fams.mp ha).1 _ hY hz⟩),ht _ hY⟩
  · rintro ⟨X,a⟩ hx ⟨Y,b⟩ hy he
    change a = b at he
    subst b
    have hx' : B ∪ U a = X := (mem_filter.mp (mem_sigma.mp hx).2).2
    have hy' : B ∪ U a = Y := (mem_filter.mp (mem_sigma.mp hy).2).2
    rw [← hx',← hy']
  · intro p hp
    have h : B ∪ U p.2 = p.1 := (mem_filter.mp (mem_sigma.mp hp).2).2
    have hcard : p.1.card ≤ B.card + ∑ Y ∈ p.2, Y.card := by
      rw [← h]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have hpow : w^p.1.card ≤ w^B.card * ∏ Y ∈ p.2, w^Y.card := by
      rw [prod_pow_eq_pow_sum,← pow_add]
      exact pow_le_pow_right₀ hw hcard
    refine (mul_le_mul_of_nonneg_right hpow (mul_nonneg (by positivity)
      (prod_nonneg fun Y _ => hk Y))).trans_eq ?_
    dsimp only [C,g]
    rw [prod_mul_distrib]
    ring

theorem unit_polymer (hL : 1 ≤ L) (hB : Layer B) (hk : ∀ X, 0 ≤ k X)
    (hz : ∀ X, ¬ Conn (Tch L) X → k X = 0) (hβ : 0 ≤ β)
    (hn : polymerNorm L 0 0 (fun X => ENNReal.ofReal |k X|) ≤ ENNReal.ofReal β) :
    polymerNorm L 0 0 (fun X => ENNReal.ofReal
      (∑ a ∈ collections L B X, (2:ℝ)^B.card * ∏ Y ∈ a, k Y)) ≤
        ENNReal.ofReal (unitCost L B β) := by
  unfold polymerNorm
  refine iSup_le fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  have hs : ∀ Y ∈ S.image Subtype.val, Layer Y := by
    intro Y hY
    obtain ⟨Z,_,rfl⟩ := mem_image.mp hY
    exact Z.property.1.2
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (unit_sum hL hB hk hz hβ hn _ hs))
  rw [sum_image (fun _ _ _ _ h => Subtype.ext h),ENNReal.ofReal_sum_of_nonneg]
  · refine sum_le_sum fun Y _ => ?_
    rw [ENNReal.ofReal_mul (by positivity),polymerWeight,zero_mul,Real.rpow_zero,one_mul,pow_mul]
  · exact fun Y _ => mul_nonneg (by positivity) (sum_nonneg fun a _ =>
      mul_nonneg (by positivity) (prod_nonneg fun y _ => hk y))

end
end ConformalPhi4.Limit
