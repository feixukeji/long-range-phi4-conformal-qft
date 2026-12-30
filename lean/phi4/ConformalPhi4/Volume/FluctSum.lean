import ConformalPhi4.Volume.ExtractSum
import ConformalPhi4.Volume.Support

/-! Closure weights in the presence of winding sets. The weight base b is
free and may grow as the coupling decreases. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Tiling BMS Cluster Polymer ActBound Extraction Reblock Classical

attribute [local irreducible] Dg
local instance (priority := high) fsumEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] [NeZero L] {b c p r m n T : ℝ}

def boost (b : ℝ) := b*2*Real.exp 1*Real.exp 1
def loadFactor (c : ℝ) := 2*Real.exp 1*Real.exp 1*c
def shortPart (k : Pol a ℝ) : Pol a ℝ := fun X => if X.card ≤ 8 then k X else 0

def fluctCost (a L : ℕ) [NeZero a] [NeZero L] (c p : ℝ) (k : Pol (a*L) ℝ) : Pol a ℝ :=
  nact Adj (cl (parent a L)) ((polys univ).disjSum univ) (Ok Adj)
    (Sum.elim (fun Y => c^Y.card * k Y) (fun _ => c*p))

def fluctBudget (L : ℕ) (b c p m n T : ℝ) :=
  (Dg L:ℝ) * ((loadFactor c)^8 * n + T⁻¹ * m + b * loadFactor c * p)

lemma boost_one (hb : 1 ≤ b) : 1 ≤ boost b :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb one_le_two) one_exp) one_exp

lemma load_one (hc : 1 ≤ c) : 1 ≤ loadFactor c :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two one_exp)
      one_exp) hc

lemma boost_factor (b c : ℝ) : boost b * c = b * loadFactor c := by
  unfold boost loadFactor; ring

lemma weight_gap {s t : ℕ} (hc : 1 ≤ c) (hT : 1 ≤ T) (hb : T * c^9 ≤ b)
    (hs : 9 ≤ s) (ht : 9*t ≤ 8*s) :
    b^t * c^s ≤ T⁻¹ * b^s := by
  let u := s-t
  have hu : 1 ≤ u := by unfold u; omega
  have h₁ : 0 < T := zero_lt_one.trans_le hT
  have h₂ : 0 < c := zero_lt_one.trans_le hc
  have h₃ : 0 < b := (show 0 < T*c^9 by positivity).trans_le hb
  have he : T*c^s ≤ b^u := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb u)
    rw [mul_pow,← pow_mul]
    exact mul_le_mul (le_self_pow₀ hT (by omega : u ≠ 0)) (pow_le_pow_right₀ hc (by unfold u; omega))
      (by positivity) (by positivity)
  rw [le_inv_mul_iff₀ h₁,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg h₃.le _)).trans_eq
    (by rw [← pow_add,show t+u=s by unfold u; omega])

lemma cost_per_set (hL : 180 ≤ L) (hc : 1 ≤ c) (hT : 1 ≤ T) (hb : T * (loadFactor c)^9 ≤ b)
    (k : Pol (a*L) ℝ) (hk : ∀ Y, 0 ≤ k Y) (hs : Supported k) (Y : Finset (Site (a*L))) :
    boost b ^ (Y.image (parent a L)).card * (c^Y.card * k Y) ≤
      (loadFactor c)^8 * (b^Y.card * shortPart k Y) + T⁻¹ * (b^Y.card * k Y) := by
  have hh := load_one hc
  have h₁ : 1 ≤ b := (one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ hh)).trans hb
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hn := hk Y
  by_cases hy : Y.card ≤ 8
  · rw [shortPart,if_pos hy,← mul_assoc,← mul_assoc]
    refine le_add_of_le_of_nonneg ?_ (by have := zero_le_one.trans h₁; positivity)
    refine mul_le_mul_of_nonneg_right ?_ hn
    refine le_trans (b := boost b ^ Y.card * c ^ Y.card)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (boost_one h₁) card_image_le)
        (pow_nonneg (zero_le_one.trans hc) _)) ?_
    rw [← mul_pow,boost_factor,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh hy) (pow_nonneg (zero_le_one.trans h₁) _)
  rw [shortPart,if_neg hy,mul_zero,mul_zero,zero_add]
  by_cases hco : Conn Adj Y
  swap
  · simp [hs Y hco]
  have hsh := parent_shrink hL hco (by omega)
  have hq := weight_gap hh hT hb (by omega : 9 ≤ Y.card) hsh
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hq) hn
  have he : boost b = b * (2*Real.exp 1*Real.exp 1) := by unfold boost; ring
  rw [he,mul_pow,mul_assoc,loadFactor,mul_pow _ c]
  have hp := zero_le_one.trans h₁
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le one_le_two one_exp) one_exp) card_image_le)
    (pow_nonneg (zero_le_one.trans hc) _)) (pow_nonneg hp _)

lemma incident_cover {q : Site (a*L) → Site a} {S : Finset (Finset (Site (a*L)))}
    {f : Finset (Site (a*L)) → ℝ} (hf : ∀ Y, 0 ≤ f Y) {B : ℝ}
    (h : ∀ i, ∑ Y ∈ S.filter (fun Y => i ∈ Y), f Y ≤ B) (x : Site a) :
    ∑ Y ∈ S.filter (fun Y => x ∈ Y.image q), f Y ≤
      ((univ.filter (fun i => q i = x)).card : ℝ) * B := by
  let I := univ.filter (fun i => q i = x)
  have hu := sum_le_sum (s := I) (fun i _ => h i)
  rw [sum_const,nsmul_eq_mul] at hu
  refine le_trans ?_ hu
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun Y _ => ?_
  have hn (i : Site (a*L)) (_ : i ∈ I) : 0 ≤ if i ∈ Y then f Y else 0 := by
    split <;> [exact hf _; exact le_rfl]
  split
  · rename_i hx
    obtain ⟨i,hi,he⟩ := mem_image.mp hx
    exact (le_of_eq (if_pos hi).symm).trans (single_le_sum hn (mem_filter.mpr ⟨mem_univ _,he⟩))
  exact sum_nonneg hn

theorem fluctuation_sum (ho : Odd L) (hL : 180 ≤ L)
    (hc : 1 ≤ c) (hp : 0 ≤ p) (hT : 1 ≤ T) (hb : T * (loadFactor c)^9 ≤ b)
    {k : Pol (a*L) ℝ} (hs : Supported k)
    (hk : RootBound b k m) (hm : 0 ≤ m) (hn : 0 ≤ n) (hu : RootBound b (shortPart k) n)
    (ht : 27 * fluctBudget L b c p m n T ≤ 1) :
    RootBound (b*2*Real.exp 1) (fluctCost a L c p k) (fluctBudget L b c p m n T) := by
  have hh := load_one hc
  have h₁ : 1 ≤ b := (one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ hh)).trans hb
  have h₂ := zero_le_one.trans h₁
  have h₃ := zero_le_one.trans hh
  have ht' : 0 < T := zero_lt_one.trans_le hT
  have hc' := zero_le_one.trans hc
  have hg := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ one_le_two) one_exp
  unfold fluctCost
  refine tree_sum _ hg ?_ (by unfold fluctBudget; positivity) ?_ ht
  · rintro (Y|x)
    · exact mul_nonneg (pow_nonneg hc' _) (hk.nonneg Y)
    exact mul_nonneg hc' hp
  intro x
  unfold cl
  rw [incident_sum]
  let S := polys (univ : Finset (Site (a*L)))
  let f := fun Y : Finset (Site (a*L)) =>
    boost b ^ (Y.image (parent a L)).card * (c^Y.card * k Y)
  have hf (Y) : 0 ≤ f Y := mul_nonneg (pow_nonneg (zero_le_one.trans (boost_one h₁)) _)
    (mul_nonneg (pow_nonneg hc' _) (hk.nonneg _))
  have hroot (i) : ∑ Y ∈ S.filter (fun Y => i ∈ Y), f Y ≤
      (loadFactor c)^8*n + T⁻¹*m := by
    refine (sum_le_sum (fun Y _ => cost_per_set hL hc hT hb k hk.nonneg hs Y)).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    have hsmall := hu.incident h₂ i
    exact add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity))
      (mul_le_mul_of_nonneg_left (hk.incident h₂ i) (by positivity))
  have hi := incident_cover (q := parent a L) hf hroot x
  have he : incident (univ : Finset (Site (a*L))) (fun i => {parent a L i})
      (boost b) (fun _ => c*p) x =
      ((univ.filter (fun i => parent a L i = x)).card:ℝ) * (b * loadFactor c * p) := by
    unfold incident
    simp only [mem_singleton,card_singleton,pow_one,sum_const,nsmul_eq_mul,
      ← mul_assoc,boost_factor]
    rw [show (univ.filter (fun i => x = parent a L i)) = univ.filter (fun i => parent a L i = x) by
      ext i; simp [eq_comm]]
  refine (add_le_add hi he.le).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_right (fibre_count ho x) (by positivity)

def stepCost (a L : ℕ) [NeZero a] [NeZero L] (c p r : ℝ) (k : Pol (a*L) ℝ) :=
  exCost r (fluctCost a L c p k)

theorem step_sum (ha : 9 ≤ a) (ho : Odd L) (hL : 180 ≤ L)
    (hc : 1 ≤ c) (hp : 0 ≤ p) (hr : 0 ≤ r) (hT : 1 ≤ T) (hb : T * (loadFactor c)^9 ≤ b)
    {k : Pol (a*L) ℝ} (hs : Supported k)
    (hk : RootBound b k m) (hm : 0 ≤ m) (hn : 0 ≤ n) (hu : RootBound b (shortPart k) n)
    (ht : 27 * (fluctBudget L b c p m n T + 2*smallCost L b r) ≤ 1) :
    RootBound b (stepCost a L c p r k) (fluctBudget L b c p m n T + 2*smallCost L b r) := by
  have hh := load_one hc
  have h₁ : 1 ≤ b := (one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ hh)).trans hb
  have h₂ := zero_le_one.trans h₁
  have h₃ := zero_le_one.trans hh
  have ht' : 0 < T := zero_lt_one.trans_le hT
  exact extraction_sum ha ho.pos h₁ hr (by unfold fluctBudget; positivity)
    (fluctuation_sum ho hL hc hp hT hb hs hk hm hn hu
      (by linarith [smallCost_nonneg L b hr])) ht

end
end ConformalPhi4.Volume
