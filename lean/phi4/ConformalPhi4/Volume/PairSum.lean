import ConformalPhi4.Volume.SingleSum

/-! The separated terminal pair, before adding merged terms. -/
open Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Cluster Polymer Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m b c κ τ : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {w w' : Varying} {x y : Blk} {v v' : Finset Blk → ℂ}

def separated {ι : Type} (T : ι → ι → Prop) (r : Finset ι → ℝ)
    (u w : Finset ι → ℂ) (p : Finset ι × Finset ι) :=
  if Apart T p.1 p.2 then w p.1 * (u p.2 * (r (p.1 ∪ p.2):ℂ)) else 0

def endPair (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (v v' : Finset Blk → ℂ) :=
  ∑' p, separated (Tch P.L) (rInfinite A g m n) v v' p

def pairRatio (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (w w' : Activities a) :=
  let K := fun X => torusK A g m n a X 0
  let V := siteWeight a A g m n 0
  Pair V K (fun X => w X 0) (fun X => w' X 0) / Z V K

theorem pairRatio_sum (hc : A.Critical g m) (n : ℕ) (w w' : Activities a) :
    pairRatio a A g m n w w' =
      ∑ p, separated Adj (terminal a A g m n) (fun X => w X 0) (fun Y => w' Y 0) p := by
  unfold pairRatio
  rw [pair_ratio,Fintype.sum_prod_type]
  simp only [sum_filter,mul_sum,separated,terminal_eq hc, mul_ite,mul_zero]
  congr!

lemma eventual_pair_inj (S : Finset (Finset Blk × Finset Blk))
    (h : ∀ p ∈ S, Level p.1 ∧ Level p.2) :
    ∀ᶠ q : ℕ in atTop, Set.InjOn (fun p : Finset Blk × Finset Blk =>
      (project (q+3) p.1,project (q+3) p.2)) S := by
  have h₁ := eventually_project_inj (S.image Prod.fst) (by
    intro X hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx; exact (h p hp).1)
  have h₂ := eventually_project_inj (S.image Prod.snd) (by
    intro X hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx; exact (h p hp).2)
  filter_upwards [h₁,h₂] with q hu hv
  exact fun p hp t ht he => Prod.ext (hu (mem_image_of_mem _ hp) (mem_image_of_mem _ ht)
    (congrArg Prod.fst he)) (hv (mem_image_of_mem _ hp) (mem_image_of_mem _ ht) (congrArg Prod.snd he))

local instance (priority := high) pairSumEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

lemma project_sum_union (a : ℕ) (X Y : Finset Blk) :
    project a (X ∪ Y) = project a X ∪ project a Y := by
  rw [project_union]; congr!

theorem terminal_pair_sum (room : TerminalRoom A) (hc : A.Critical g m) (n : ℕ)
    (hw : ∀ᶠ q in atTop, NormBound A κ (w q) b) (hv : LocalLimit w x v)
    (hw' : ∀ᶠ q in atTop, NormBound A τ (w' q) c) (hv' : LocalLimit w' y v') :
    Summable (separated (Tch P.L) (rInfinite A g m n) v v') ∧
      Tendsto (fun q => pairRatio (q+3) A g m n (w q) (w' q)) atTop
        (𝓝 (endPair A g m n v v')) := by
  let p := fun (q : ℕ) (a : Finset Blk × Finset Blk) => (project (q+3) a.1,project (q+3) a.2)
  let F := fun q : ℕ => separated Adj (terminal (q+3) A g m n)
    (fun X => w q X 0) (fun Y => w' q Y 0)
  let f := separated (Tch P.L) (rInfinite A g m n) v v'
  let d := fun (q : ℕ) (Z : Finset (Site (q+3)) × Finset (Site (q+3))) => Z.1.card + Z.2.card
  have hpt (Z : Finset Blk × Finset Blk) (hz : Level Z.1 ∧ Level Z.2) :
      Tendsto (fun q => F q (p q Z)) atTop (𝓝 (f Z)) := by
    have hu : Level (Z.1 ∪ Z.2) := fun i hi => (mem_union.mp hi).elim (hz.1 i) (hz.2 i)
    have he := project_apart P.odd.pos hz.1 hz.2
    by_cases ha : Apart (Tch P.L) Z.1 Z.2
    · unfold f separated
      rw [if_pos ha]
      refine ((hv'.limit Z.1 hz.1).mul ((hv.limit Z.2 hz.2).mul
        ((Complex.continuous_ofReal.tendsto _).comp (terminal_limit room hc n hu)))).congr' ?_
      filter_upwards [he] with q hq
      simp only [F,p,separated,Function.comp_apply,project_sum_union,if_pos (hq.mpr ha)]
      congr!
    unfold f separated
    rw [if_neg ha]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with q hq
    simp only [F,p,separated,if_neg (mt hq.mp ha)]
  have hB : ∀ᶠ q in atTop, ∑ Z, 2^(d q Z) * ‖F q Z‖ ≤ c*b := by
    filter_upwards [hw,hv.atRoot,hw',hv'.atRoot,eventually_ge_atTop 26] with q h₁ h₂ h₃ h₄ ha
    have hh := h₁.total h₂
    have hh' := h₃.total h₄
    refine le_trans ?_ (mul_le_mul hh' hh (sum_nonneg fun _ _ => by positivity)
      ((sum_nonneg fun _ _ => by positivity).trans hh'))
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_le_sum fun Y _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun X _ => ?_
    simp only [F,d,separated]
    split
    swap
    · rw [norm_zero,mul_zero]; positivity
    rw [norm_mul,norm_mul]
    have hb := (norm_terminal room hc n (by omega : 29 ≤ q+3) (Y ∪ X)).trans
      (pow_le_pow_right₀ one_le_two (card_union_le _ _))
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (norm_nonneg _)) (by positivity)) ?_
    rw [pow_add]
    simp only [show (4:ℝ) = 2^2 by norm_num,pow_right_comm (2:ℝ) 2]
    exact le_of_eq (by ring)
  have h0 (Z : Finset Blk × Finset Blk) (hz : ¬ (Level Z.1 ∧ Level Z.2)) : f Z = 0 := by
    by_cases hh : Level Z.1
    · simp [f,separated,hv.valid _ (fun h => hz ⟨hh,h⟩)]
    simp [f,separated,hv'.valid _ hh]
  have ht := tight_sum (fun Z => Level Z.1 ∧ Level Z.2) p d F f eventual_pair_inj hpt h0 hB
  have he := ht (fun n => by
    obtain ⟨S,hS,hs⟩ := hv.small (hw.mono fun _ h => h.2.1) n
    obtain ⟨T,hT,ht⟩ := hv'.small (hw'.mono fun _ h => h.2.1) n
    refine ⟨T ×ˢ S,fun _ hz => ⟨hT _ (mem_product.mp hz).1,hS _ (mem_product.mp hz).2⟩,?_⟩
    filter_upwards [hs,ht] with q hq hq' Z hn hd
    unfold F separated at hn
    split at hn
    swap
    · exact (hn rfl).elim
    unfold d at hd
    obtain ⟨Y,hy,he⟩ := hq' _ (left_ne_zero_of_mul hn) (by omega)
    obtain ⟨X,hx,hf⟩ := hq _ (left_ne_zero_of_mul (right_ne_zero_of_mul hn)) (by omega)
    have h : (Y,X) ∈ T ×ˢ S := mem_product.mpr ⟨hy,hx⟩
    rw [← show p q (Y,X) = Z from Prod.ext he hf]
    exact @mem_image_of_mem _ _ (Classical.typeDecidableEq _) _ _ _ h)
  exact ⟨he.1,he.2.congr fun _ => (pairRatio_sum hc n _ _).symm⟩

end
end ConformalPhi4.Volume
