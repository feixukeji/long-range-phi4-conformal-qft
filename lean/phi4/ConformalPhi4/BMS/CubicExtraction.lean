import ConformalPhi4.BMS.CubicAlgebra

/-! 抽取的三阶差。只有单个左标号的族有贡献；真空因子只用到常数项。 -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.BMS.Order.Interpolation.Cubic
open Flow Flow.FC Tiling Classical Polymer Cluster Extraction
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {L : ℕ} {Z Λ : Finset Blk} {S : Finset (Finset Blk)}
  {K K' : ℂ → Finset Blk → ℂ} {F F' : ℂ → Finset Blk → Blk → ℂ}
  {E E' : ℂ → Blk → ℂ}
  {k : Finset Blk → ℂ} {f : Finset Blk → Blk → ℂ} {e : Blk → ℂ}

private def ep (F : ℂ → Finset Blk → Blk → ℂ) (z : ℂ) (W : Finset Blk) (i : Blk) :=
  Complex.exp (F z W i)
private def em (F : ℂ → Finset Blk → Blk → ℂ) (z : ℂ) (W : Finset Blk) (i : Blk) :=
  Complex.exp (-F z W i)

private lemma product_diff (hF : ∀ W i, Pair (fun z => F z W i) (fun z => F' z W i) 0 (f W i))
    (W : Finset Blk) :
    Pair (fun z => Extraction.wt (ep F z W) W - 1) (fun z => Extraction.wt (ep F' z W) W - 1) 0
      (∑ i ∈ W, f W i) := by
  have h := Pair.prod1 (F := fun i z => ep F z W i) (G := fun i z => ep F' z W i)
    (B := f W) W (fun i _ => (hF W i).exp0)
  simpa only [sub_self,sub_zero] using! h.sub (Pair.const 1)

private lemma jp (T : Blk → Blk → Prop)
    (hF : ∀ W i, Pair (fun z => F z W i) (fun z => F' z W i) 0 (f W i))
    (S : Finset (Finset Blk)) (Y : Finset Blk) :
    Pair (fun z => Jp T (ep F z) S Y) (fun z => Jp T (ep F' z) S Y) 0
      (if Y ∈ S then ∑ i ∈ Y, f Y i else 0) := by
  let P := fun z W => Extraction.wt (ep F z W) W - 1
  let Q := fun z W => Extraction.wt (ep F' z W) W - 1
  let b := fun W => ∑ i ∈ W, f W i
  have he : (∑ W ∈ S.filter (fun W => id W = Y), b W) =
      (if Y ∈ S then ∑ i ∈ Y, f Y i else 0) := by rw [sum_filter]; simp [b]
  rw [← he]
  refine regroup T id S Y (F := fun z A => ∏ W ∈ A, P z W)
    (G := fun z A => ∏ W ∈ A, Q z W) b ?_ ?_
  · intro i _ _
    simp only [prod_singleton]
    exact product_diff hF i
  · intro A _ hA _ hcard
    have h := Pair.prod0 (F := fun W z => P z W) (G := fun W z => Q z W)
      (B := b) A hA.1 (fun W _ => product_diff hF W)
    rwa [if_neg hcard] at h

private def coeff (w : Blk → ℂ) (k : Finset Blk → ℂ) (f : Finset Blk → Blk → ℂ)
    (S : Finset (Finset Blk)) (Y : Finset Blk) :=
  k Y - Extraction.wt w Y * (if Y ∈ S then ∑ i ∈ Y, f Y i else 0)

private lemma kt (T : Blk → Blk → Prop) (w : Blk → ℂ)
    (hK : ∀ Y, Pair (fun z => K z Y) (fun z => K' z Y) 0 (k Y))
    (hF : ∀ W i, Pair (fun z => F z W i) (fun z => F' z W i) 0 (f W i))
    (S : Finset (Finset Blk)) (Y : Finset Blk) :
    Pair (fun z => Kt T w (K z) (ep F z) S Y) (fun z => Kt T w (K' z) (ep F' z) S Y) 0
      (coeff w k f S Y) := by
  simpa only [mul_zero,zero_add,sub_zero] using!
    (hK Y).sub ((Pair.const (Extraction.wt w Y)).mul (jp T hF S Y))

private lemma new_weight (w : Blk → ℂ)
    (hF : ∀ W i, Pair (fun z => F z W i) (fun z => F' z W i) 0 (f W i))
    (S : Finset (Finset Blk)) (Y : Finset Blk) :
    ∃ b, Pair (fun z => Extraction.wt (newW w (ep F z) S) Y)
      (fun z => Extraction.wt (newW w (ep F' z) S) Y) (Extraction.wt w Y) b := by
  let U := fun (i : Blk) => S.filter (fun W => i ∈ W)
  let b := fun i => ∑ W ∈ U i, f W i
  have hi (i) : Pair (fun z => ∏ W ∈ U i, ep F z W i) (fun z => ∏ W ∈ U i, ep F' z W i)
      1 (b i) :=
    Pair.prod1 (F := fun W z => ep F z W i) (G := fun W z => ep F' z W i)
      (B := fun W => f W i) _ fun W _ => (hF W i).exp0
  have h := (Pair.const (Extraction.wt w Y)).mul
    (Pair.prod1 (F := fun i z => ∏ W ∈ U i, ep F z W i)
      (G := fun i z => ∏ W ∈ U i, ep F' z W i) (B := b) Y fun i _ => hi i)
  refine ⟨Extraction.wt w Y * ∑ i ∈ Y, b i,?_⟩
  simp only [Extraction.wt,newW,prod_mul_distrib]
  simpa only [Extraction.wt,mul_one,zero_add] using! h

private lemma many (T : Blk → Blk → Prop) (w : Blk → ℂ)
    (hK : ∀ Y, Pair (fun z => K z Y) (fun z => K' z Y) 0 (k Y))
    (hF : ∀ W i, Pair (fun z => F z W i) (fun z => F' z W i) 0 (f W i))
    (S : Finset (Finset Blk)) (Y : Finset (Finset Blk ⊕ Finset Blk)) (hy : Y.Nonempty)
    (hn : Y.card ≠ 1) :
    Pair (fun z => Extraction.term T w (K z) (ep F z) (em F z) S Y)
      (fun z => Extraction.term T w (K' z) (ep F' z) (em F' z) S Y) 0 0 := by
  by_cases hv : Valid T Y
  swap
  · simp only [Extraction.term,if_neg hv]
    exact Pair.const 0
  let D := U Y.toLeft
  let A := fun z => Sum.elim (Kt T w (K z) (ep F z) S)
    (fun W => Extraction.wt (em F z W) (W \ D) - 1)
  let B := fun z => Sum.elim (Kt T w (K' z) (ep F' z) S)
    (fun W => Extraction.wt (em F' z W) (W \ D) - 1)
  let b := Sum.elim (coeff w k f S) (fun W => ∑ i ∈ W \ D, -f W i)
  have hi (i) : Pair (fun z => A z i) (fun z => B z i) 0 (b i) := by
    cases i with
    | inl X => exact kt T w hK hF S X
    | inr W =>
      have hem (i) : Pair (fun z => em F z W i) (fun z => em F' z W i) 1 (-f W i) := by
        have hh := (hF W i).neg
        rw [neg_zero] at hh
        exact hh.exp0
      have h := Pair.prod1 (F := fun i z => em F z W i) (G := fun i z => em F' z W i)
        (B := fun i => -f W i) (W \ D) (fun i _ => hem i)
      simpa only [sub_self,sub_zero] using! h.sub (Pair.const 1)
  have h := Pair.prod0 (F := fun i z => A z i) (G := fun i z => B z i)
    (B := b) Y hy (fun i _ => hi i)
  rw [if_neg hn] at h
  have split (g : Finset Blk ⊕ Finset Blk → ℂ) :
      (∏ i ∈ Y, g i) = (∏ X ∈ Y.toLeft, g (.inl X)) * (∏ W ∈ Y.toRight, g (.inr W)) := by
    conv_lhs => rw [← toLeft_disjSum_toRight (u := Y)]
    exact prod_disjSum ..
  simp only [split] at h
  obtain ⟨c,hc⟩ := new_weight w hF S (supp (Sum.elim id id) Y \ D)
  simp only [Extraction.term,if_pos hv,mul_assoc]
  simpa only [mul_zero,add_zero] using! hc.mul h

private lemma extracted (T : Blk → Blk → Prop) (w : Blk → ℂ)
    (hK : ∀ Y, Pair (fun z => K z Y) (fun z => K' z Y) 0 (k Y))
    (hF : ∀ W i, Pair (fun z => F z W i) (fun z => F' z W i) 0 (f W i))
    (S : Finset (Finset Blk)) (hz : Z ∈ polys Λ) :
    Pair (fun z => extr T Λ w (K z) (ep F z) (em F z) S Z)
      (fun z => extr T Λ w (K' z) (ep F' z) (em F' z) S Z) 0 (coeff w k f S Z) := by
  let b := Sum.elim (coeff w k f S) (fun _ : Finset Blk => (0:ℂ))
  have he : (∑ i ∈ ((polys Λ).disjSum S).filter (fun i => Sum.elim id id i = Z), b i) =
      coeff w k f S Z := by
    have hmem : Sum.inl Z ∈ ((polys Λ).disjSum S).filter (fun i => Sum.elim id id i = Z) :=
      mem_filter.mpr ⟨inl_mem_disjSum.mpr hz,rfl⟩
    rw [sum_eq_single_of_mem _ hmem]
    · rfl
    · rintro (X|W) hi hn
      · exact (hn (congrArg Sum.inl (show X = Z from (mem_filter.mp hi).2))).elim
      · rfl
  rw [← he]
  refine regroup T (Sum.elim id id) ((polys Λ).disjSum S) Z
    (F := fun z => Extraction.term T w (K z) (ep F z) (em F z) S)
    (G := fun z => Extraction.term T w (K' z) (ep F' z) (em F' z) S)
    b ?_ (fun Y _ hy _ hn => many T w hK hF S Y hy.1 hn)
  rintro (X|W) _ _
  · let Y : Finset (Finset Blk ⊕ Finset Blk) := {.inl X}
    have h₁ : Y.toLeft = {X} := by ext; simp [Y]
    have h₂ : Y.toRight = ∅ := by ext; simp [Y]
    have hv : Valid T Y := by
      rw [Valid,h₁,h₂]
      exact ⟨fun _ ha _ hb hn => (hn ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim,
        fun _ h => (notMem_empty _ h).elim⟩
    have h₃ : supp (Sum.elim id id) Y \ U Y.toLeft = ∅ := by simp [Y,supp,U,h₁]
    rw [h₁] at h₃
    dsimp only [Y] at hv h₁ h₂ h₃
    simp only [Extraction.term,if_pos hv,h₃,h₁,h₂,prod_empty,prod_singleton,Extraction.wt,one_mul,mul_one]
    exact kt T w hK hF S X
  · let Y : Finset (Finset Blk ⊕ Finset Blk) := {.inr W}
    have hv : ¬ Valid T Y := by
      intro h
      have h₁ : Y.toLeft = ∅ := by ext; simp [Y]
      exact h.2 W (mem_toRight.mpr (mem_singleton_self _))
        (by simp [h₁,U,Apart])
    dsimp only [Y] at hv
    simp only [Extraction.term,if_neg hv]
    exact Pair.const 0

theorem extract_pair (L : ℕ) (w : Blk → ℂ)
    (hK : ∀ Y, Pair (fun z => K z Y) (fun z => K' z Y) 0 (k Y))
    (hF : ∀ W i, Pair (fun z => F z W i) (fun z => F' z W i) 0 (f W i))
    (hE : ∀ i, Pair (fun z => E z i) (fun z => E' z i) 0 (e i))
    (hz : Z ∈ polys Λ) :
    Pair (fun z => extractStep L Λ w (K z) (F z) (E z) Z)
      (fun z => extractStep L Λ w (K' z) (F' z) (E' z) Z) 0
      (k Z - Extraction.wt w Z * (if Z ∈ SmA L Λ then ∑ i ∈ Z, f Z i else 0)) := by
  have hv := Pair.prod1 (F := fun i z => Complex.exp (E z i))
    (G := fun i z => Complex.exp (E' z i)) (B := e) Z (fun i _ => (hE i).exp0)
  simpa only [mul_zero,zero_add,one_mul] using!
    hv.inv1.mul (extracted (Tch L) w hK hF (SmA L Λ) hz)

end
end ConformalPhi4.BMS.Order.Interpolation.Cubic
