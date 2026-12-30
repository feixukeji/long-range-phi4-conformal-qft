import ConformalPhi4.Limit.Fluctuation

/-! 抽取的有限和及带源一步的极限。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Polymer Reblock Extraction Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε : ℝ} {A : D.Dynamics P ε} {Z : Finset Blk} {j : E3 → ℝ}
  {w : Index A → Data A}

lemma extr_limit {v : Index A → Blk → ℂ} {K : Index A → Finset Blk → ℂ}
    {F : Index A → Finset Blk → Blk → ℂ} (hv : ∀ x, Converges A fun i => v i x)
    (hk : ∀ X, Converges A fun i => K i X) (hf : ∀ X x, Converges A fun i => F i X x)
    (Λ Z : Finset Blk) (S : Finset (Finset Blk)) :
    Converges A fun i => extr (Tch P.L) Λ (v i) (K i)
      (fun X x => Complex.exp (F i X x)) (fun X x => Complex.exp (-F i X x)) S Z := by
  let a := fun i X x => Complex.exp (F i X x)
  have hn (x) : Converges A (fun i => newW (v i) (a i) S x) :=
    (hv x).mul (Converges.prod _ fun W _ => (hf W x).cexp)
  have hp (X) : Converges A (fun i => Jp (Tch P.L) (a i) S X) := by
    unfold Jp Extraction.act
    exact Converges.sum _ fun t _ => Converges.prod _ fun Y _ =>
      (Converges.prod _ fun x _ => (hf Y x).cexp).sub (Converges.const _)
  have hu (X) : Converges A (fun i => Kt (Tch P.L) (v i) (K i) (a i) S X) :=
    (hk X).sub ((Converges.prod _ fun x _ => hv x).mul (hp X))
  unfold extr Extraction.act
  refine Converges.sum _ fun t _ => ?_
  unfold Extraction.term
  split
  · exact ((Converges.prod _ fun x _ => hn x).mul (Converges.prod _ fun X _ => hu X)).mul
      (Converges.prod _ fun W _ =>
        (Converges.prod _ fun x _ => (hf W x).neg.cexp).sub (Converges.const _))
  · exact Converges.const _

def extract (A : D.Dynamics P ε) (k : ℕ) (φ : Fld A Z) (i : Index A) (W : Finset Blk) (l : Blk) :=
  if hl : l ∈ Z then stepF₀ P.L ε A.J.D.cov A.J.M.P (state A k i) W l +
    stepF₁ P.L ε A.J.D.cov A.J.M.P (state A k i) W l (restrictField (singleton_subset_iff.mpr hl) φ)
  else 0

def vacuum (A : D.Dynamics P ε) (k : ℕ) (i : Index A) (l : Blk) :=
  ∑ W ∈ sm P.L l, stepF₀ P.L ε A.J.D.cov A.J.M.P (state A k i) W l

lemma extract_limit (k : ℕ) (φ : Fld A Z) (W : Finset Blk) (l : Blk) :
    Converges A (fun i => extract A k φ i W l) := by
  unfold extract
  split
  · exact (F₀_limit _ _ _ _).add (F₁_limit _ _ _ _ _)
  · exact Converges.const _

lemma vacuum_limit (A : D.Dynamics P ε) (k : ℕ) (Z : Finset Blk) :
    Converges A fun i => (∏ l ∈ Z, Complex.exp (vacuum A k i l))⁻¹ := by
  simp only [← Complex.exp_sum,← Complex.exp_neg]
  refine Converges.cexp (Converges.neg (Converges.sum _ fun l _ => ?_))
  unfold vacuum
  exact Converges.sum _ fun _ _ => F₀_limit ..

def filled (A : D.Dynamics P ε) (k : ℕ) (j : E3 → ℝ) (w : Index A → Data A)
    (i : Index A) : Data A := corner A i.2.val.1 i.2.val.2 (i.1+k) j (w i) 0 1 0

lemma filled_eq (A : D.Dynamics P ε) (k : ℕ) (j : E3 → ℝ) (w : Index A → Data A)
    (i : Index A) (hz : IsPoly P.L 1 Z) (φ : Fld A Z) :
    filled A k j w i Z φ = finiteStep P.L A.J.M.P (nb Z)
      (fine A k φ i) (color A k φ j w i) (noise A k φ i) (extract A k φ i) (vacuum A k i) Z := by
  simp only [filled,corner,if_pos hz,one_mul,zero_mul,add_zero]
  congr 1
  funext X ζ
  unfold color colored pulled
  split
  · rfl
  · simp

theorem filled_limit (he : P.A*ε ≤ 1) (hw : Controlled A w)
    (ha : ∀ i X, origin 0 ∉ X → ∀ φ, w i X φ = 0) (k : ℕ)
    (hz : IsPoly P.L 1 Z) (φ : Fld A Z) (hj : Ward1.BC j) :
    Converges A fun i => filled A k j w i Z φ := by
  simp_rw [fun i => filled_eq A k j w i hz φ,finiteStep]
  refine (vacuum_limit A k Z).mul (extr_limit ?_ (fluct_limit he hw ha k hz φ hj)
    (extract_limit k φ) _ _ _)
  intro l
  unfold blockedWeight Extraction.wt
  exact Converges.prod _ fun x _ => fine_limit k φ x

lemma controlled_zero (A : D.Dynamics P ε) : Controlled A (fun _ => 0) := by
  intro X _
  refine ⟨fun _ => Regular.const 0,fun _ => Converges.const _,fun _ => ⟨0,le_rfl,?_⟩⟩
  simp

theorem step_limit (he : P.A*ε ≤ 1) (hw : Controlled A w)
    (ha : ∀ i X, origin 0 ∉ X → ∀ φ, w i X φ = 0) (k : ℕ)
    (hj : Ward1.BC j) (X : Finset Blk) (φ : Fld A X) :
    Converges A fun i => step A i.2.val.1 i.2.val.2 (i.1+k) j (w i) X φ := by
  unfold step relabelRemainder
  split
  next hx =>
    let ψ := layerFieldEquiv hx.2 1 φ
    have hz := isPoly_blockAtLayer (j := 1) P.odd.pos hx
    have h₁ := filled_limit he hw ha k hz ψ hj
    have h₀ := filled_limit he (controlled_zero A) (fun _ _ _ _ => rfl) k hz ψ hj
    refine (h₁.sub h₀).congr fun i => ?_
    simp only [oneMark,Pi.sub_apply,filled,corner,zero_mul,Pi.zero_apply,add_zero,mul_zero,
      one_mul,ψ]
  · exact Converges.const _

end
end ConformalPhi4.Limit
