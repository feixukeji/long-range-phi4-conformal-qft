import ConformalPhi4.WardMerge
import ConformalPhi4.BMSRemainderSpace

/-! 引理 9.5 的距离因子。给出支集和接触两种版本，适用于任意非负坐标界。 -/

open Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
open Tiling Cluster Polymer ConformalPhi4.Lattice Classical

variable {L i : ℕ} {X B C : Finset Blk} {d : ℝ}

/-- 两组闭块之间的最大范数距离至少为 d（以同层边长为单位）。 -/
def BlockGap (B C : Finset Blk) (d : ℝ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ C, ∃ k, d + 1 ≤ |(x.pos k : ℝ) - y.pos k|

lemma polymer_diameter (hL : 0 < L) (hp : IsPoly L i X)
    {x y : Blk} (hx : x ∈ X) (hy : y ∈ X) (k : Fin 3) :
    |(x.pos k : ℝ) - y.pos k| ≤ 2 * X.card := by
  obtain ⟨l, h1, h2, h3⟩ := Walk.exists_walk (T := Tch L) (fun _ _ => tch_symm) hp.1
  have h4 : (l.map Blk.pos).IsChain Touch := by
    rw [List.isChain_map]
    refine h1.imp_of_mem_imp fun a b ha hb hab => ?_
    have h5 : a = ⟨i, a.pos⟩ := Blk.ext (hp.2 a ((h2 a).1 ha)) rfl
    have h6 : b = ⟨i, b.pos⟩ := Blk.ext (hp.2 b ((h2 b).1 hb)) rfl
    rw [h5, h6] at hab
    exact (tch_same hL i _ _).1 hab
  have h5 := chain_near _ h4 x.pos (List.mem_map_of_mem ((h2 x).2 hx)) y.pos
    (List.mem_map_of_mem ((h2 y).2 hy)) k
  rw [List.length_map] at h5
  exact_mod_cast (by omega : |x.pos k - y.pos k| ≤ 2 * (X.card : ℤ))

lemma gap_of_contact (hL : 0 < L) (hB : ∀ b ∈ B, b.lev = i)
    (hC : C.Nonempty) (hd : BlockGap B C d) (hp : IsPoly L i X)
    (hx : C ⊆ X) (ha : ¬ Apart (Tch L) X B) : d/2 ≤ X.card := by
  unfold Apart at ha
  push Not at ha
  obtain ⟨x,hx',b,hb,ht⟩ := ha
  obtain ⟨y,hy⟩ := hC
  obtain ⟨k,hk⟩ := hd b hb y hy
  have h₁ : x = ⟨i,x.pos⟩ := Blk.ext (hp.2 x hx') rfl
  have h₂ : b = ⟨i,b.pos⟩ := Blk.ext (hB b hb) rfl
  rw [h₁,h₂] at ht
  have h₃ : |(x.pos k : ℝ) - b.pos k| ≤ 1 := by exact_mod_cast (tch_same hL i _ _).mp ht k
  rw [abs_sub_comm] at h₃
  linarith [polymer_diameter hL hp hx' (hx hy) k,
    abs_sub_le (b.pos k : ℝ) (x.pos k) (y.pos k)]

theorem weight_distance (L : ℕ) (p : ℝ) (hx : d/2 ≤ X.card) :
    polymerWeight L p X ≤ ENNReal.ofReal ((2:ℝ)^(-d/2)) * polymerWeight L (p+1) X := by
  unfold polymerWeight
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity))

theorem polymer_distance (p : ℝ) (a : Finset Blk → ℝ≥0∞)
    (h : ∀ X, IsPoly L i X → a X ≠ 0 → d/2 ≤ X.card) :
    polymerNorm L i p a ≤ ENNReal.ofReal ((2:ℝ)^(-d/2)) * polymerNorm L i (p+1) a := by
  rw [← polymerNorm_mul]
  unfold polymerNorm
  refine iSup_mono fun x => ENNReal.tsum_le_tsum fun X => ?_
  by_cases hx : a X.val = 0
  · simp [hx]
  rw [mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_distance L p (h X.val X.property.1 hx)) zero_le

/-- 同一连通团覆盖两处插入。 -/
theorem merged_distance (hL : 0 < L) (hB : B.Nonempty) (hC : C.Nonempty)
    (hd : BlockGap B C d) (p : ℝ) (a : Finset Blk → ℝ≥0∞)
    (ha : ∀ X, IsPoly L i X → a X ≠ 0 → B ∪ C ⊆ X) :
    polymerNorm L i p a ≤ ENNReal.ofReal ((2:ℝ)^(-d/2)) * polymerNorm L i (p+1) a := by
  apply polymer_distance
  intro X hp hx
  obtain ⟨x,hx'⟩ := hB
  obtain ⟨y,hy⟩ := hC
  obtain ⟨k,hk⟩ := hd x hx' y hy
  have hs := ha X hp hx
  linarith [polymer_diameter hL hp (hs (mem_union_left _ hx')) (hs (mem_union_right _ hy)) k]

/-- 引理 9.5(b) 中截取恰与 B 接触的第二个插入，权降低一阶。 -/
theorem contact_distance (hL : 0 < L) (hB : ∀ b ∈ B, b.lev = i)
    (hC : C.Nonempty) (hd : BlockGap B C d) (p : ℝ) (a : Finset Blk → ℝ≥0∞)
    (ha : ∀ X, IsPoly L i X → a X ≠ 0 → C ⊆ X) :
    polymerNorm L i (p-1) (fun X => if Apart (Tch L) X B then 0 else a X) ≤
      ENNReal.ofReal ((2:ℝ)^(-d/2)) * polymerNorm L i p a := by
  refine (polymer_distance (p-1) _ (d := d) (L := L) (i := i) ?_).trans ?_
  · intro X hp hx
    split at hx
    · exact (hx rfl).elim
    · exact gap_of_contact hL hB hC hd hp (ha X hp hx) (by assumption)
  · rw [sub_add_cancel]
    exact mul_le_mul_of_nonneg_left
      (polymerNorm_mono_poly fun _ _ => by split <;> first | exact zero_le | exact le_rfl) zero_le

end ConformalPhi4.BMS
