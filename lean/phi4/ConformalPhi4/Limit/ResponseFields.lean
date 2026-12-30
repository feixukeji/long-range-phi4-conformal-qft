import ConformalPhi4.Limit.SourceEndpoints

/-! 实际的无穷体积点值。V 是未减真空的 V′，另三项都已减去真空。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (v1 v2 NN)

structure ResponseFields where
  V : E3 → ℝ
  N : E3 → ℝ
  H : E3 → ℝ
  Q : E3 × E3 → ℝ

def fields (γ : ℕ → Measure Sm) (W W₀ : ℕ → Sm → ℝ) (Δ g μ c : ℝ) : ResponseFields where
  V := onePoint γ W (v1 g μ c)
  N := onePoint γ W (NN Δ g μ c) - onePoint γ W₀ (NN Δ g μ c)
  H := onePoint γ W (v2 g μ c) - onePoint γ W₀ (v2 g μ c)
  Q := fun p => twoPoint γ W g μ c p.1 p.2 - twoPoint γ W₀ g μ c p.1 p.2

def actual (D : DCutoff) (Δ g μ : ℝ) (L n m : ℕ) (γ : ℕ → Measure Sm) (f : Test) :=
  fields γ (weightAt D Δ g μ L n m f) (weightAt D Δ g μ L n m 0) Δ g μ (D.P Δ 0 1 0)

def BoundedMeas {E : Type*} [MeasurableSpace E] (F : E → ℝ) :=
  Measurable F ∧ ∃ B : ℝ, ∀ z, |F z| ≤ B

structure RegularFields (r : ResponseFields) : Prop where
  odd : LocallyBoundedField r.V
  act : BoundedMeas r.N
  diag : BoundedMeas r.H
  pair : BoundedMeas r.Q
  symm : ∀ x y, r.Q (x,y) = r.Q (y,x)

variable {E : Type*} [MeasurableSpace E] {F G : E → ℝ}
  {γ : ℕ → Measure Sm} {W W₀ : ℕ → Sm → ℝ} {U : ℝ → ℝ → ℝ}
  {Δ g μ c : ℝ}

lemma BoundedMeas.sub (h : BoundedMeas F) (h' : BoundedMeas G) : BoundedMeas (F-G) := by
  obtain ⟨hf,B,hB⟩ := h
  obtain ⟨hg,C,hC⟩ := h'
  exact ⟨hf.sub hg,B+C,fun z => (abs_sub _ _).trans (add_le_add (hB z) (hC z))⟩

lemma BoundedMeas.integrable {ν : Measure E} (h : BoundedMeas F) (hi : Integrable G ν) :
    Integrable (fun z => G z * F z) ν := by
  obtain ⟨hm,B,hB⟩ := h
  exact hi.mul_bdd (c := B) hm.aestronglyMeasurable (ae_of_all _ hB)

lemma PairLimit.field [∀ q, IsProbabilityMeasure (γ q)] (h : PairLimit γ W U)
    (hw : ∀ q, Measurable (W q)) (hU : Continuous (Function.uncurry U))
    {x y : E → E3} (hx : Measurable x) (hy : Measurable y) :
    BoundedMeas (fun z => localLimit γ W (atPair U (x z) (y z))) := by
  obtain ⟨B,hB⟩ := h.2.1
  exact ⟨h.meas hw hU hx hy,B,fun z => le_of_tendsto (h.tendsto _ _).abs
    (Eventually.of_forall fun _ => hB ..)⟩

lemma onePoint_field [∀ q, IsProbabilityMeasure (γ q)] (hw : ∀ q, Measurable (W q))
    {u : ℝ → ℝ} (hf : Continuous u) (h : PairLimit γ W (fun x _ => u x)) :
    BoundedMeas (onePoint γ W u) :=
  h.field hw (hf.comp continuous_fst) measurable_id measurable_id

lemma twoPoint_field [∀ q, IsProbabilityMeasure (γ q)] (hw : ∀ q, Measurable (W q))
    (h : DegreeSix γ W) (g μ c : ℝ) :
    BoundedMeas (Function.uncurry (twoPoint γ W g μ c)) :=
  (h.pair g μ c).field hw (pair_cont ..) measurable_fst measurable_snd

lemma twoPoint_symm (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) (g μ c : ℝ) (x y : E3) :
    twoPoint γ W g μ c x y = twoPoint γ W g μ c y x := by
  have he : atPair (pairPoly g μ c) x y = atPair (pairPoly g μ c) y x := funext fun _ => mul_comm ..
  rw [twoPoint,twoPoint,he]

theorem fields_regular [∀ q, IsProbabilityMeasure (γ q)]
    (h : DegreeSix γ W) (h₀ : DegreeSix γ W₀)
    (hw : ∀ q, Measurable (W q)) (hw₀ : ∀ q, Measurable (W₀ q)) (Δ g μ c : ℝ) :
    RegularFields (fields γ W W₀ Δ g μ c) := by
  refine ⟨onePoint_field hw (Ward1.v1_cont ..) (h.first ..),
    (onePoint_field hw (Ward1.NN_cont ..) (h.transport ..)).sub
      (onePoint_field hw₀ (Ward1.NN_cont ..) (h₀.transport ..)),
    (onePoint_field hw (Ward1.v2_cont ..) (h.second ..)).sub
      (onePoint_field hw₀ (Ward1.v2_cont ..) (h₀.second ..)),
    (twoPoint_field hw h g μ c).sub (twoPoint_field hw₀ h₀ g μ c),fun x y => ?_⟩
  exact congrArg₂ (· - ·) (twoPoint_symm γ W g μ c x y) (twoPoint_symm γ W₀ g μ c x y)

variable {K : E3 → E3 → ℝ} {s j : E3 → ℝ}

lemma combine_source (hj : Continuous j) (hk : Continuous (Function.uncurry K))
    (hc : HasCompactSupport (Function.uncurry K)) {V : E3 → ℝ} (hv : LocallyBoundedField V) :
    1/2 * sourcePair j K - (∫ z : E3 × E3, j z.1 * K z.1 z.2 * V z.2) = sourceTerm j V K := by
  have hi : Integrable (fun z : E3 × E3 => j z.1 * K z.1 z.2) :=
    ((hj.comp continuous_fst).mul hk).integrable_of_hasCompactSupport hc.mul_left
  have hu : Integrable (fun z : E3 × E3 => j z.1 * (j z.2 * K z.1 z.2)) :=
    ((hj.comp continuous_fst).mul ((hj.comp continuous_snd).mul hk)).integrable_of_hasCompactSupport
      hc.mul_left.mul_left
  have he : sourcePair j K = ∫ z : E3 × E3, j z.1 * (j z.2 * K z.1 z.2) := by
    refine Eq.trans ?_ (integral_prod _ hu).symm
    simp only [sourcePair,integral_const_mul]
  obtain ⟨hm,B,hB⟩ := hv
  have ht : Integrable (fun z : E3 × E3 => j z.1 * K z.1 z.2 * V z.2) :=
    hi.mul_bdd (c := B) (hm.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z => hB z.2)
  rw [he,← integral_const_mul,← integral_sub (hu.const_mul _) ht,sourceTerm]
  exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)

def localPart (r : ResponseFields) (d : ℝ) (s : E3 → ℝ) (K : E3 → E3 → ℝ) :=
  (∫ x, s x * r.N x) + d * (∫ x, s x * r.H x) +
    1/2 * (∫ z : E3 × E3, K z.1 z.2 * r.Q z)

theorem local_sub [∀ q, IsProbabilityMeasure (γ q)]
    (h : DegreeSix γ W) (h₀ : DegreeSix γ W₀)
    (hw : ∀ q, Measurable (W q)) (hw₀ : ∀ q, Measurable (W₀ q))
    (Δ g μ c p : ℝ) (hj : Continuous j) (hs : Integrable s)
    (hk : Continuous (Function.uncurry K)) (hc : HasCompactSupport (Function.uncurry K)) :
    let r := fields γ W W₀ Δ g μ c
    localRhs γ W Δ g μ c p s j K - localRhs γ W₀ Δ g μ c p s 0 K =
      localPart r (Δ*(c-p)) s K + sourceTerm j r.V K := by
  intro r
  have hi : Integrable (Function.uncurry K) := hk.integrable_of_hasCompactSupport hc
  have hp := combine_source hj hk hc (fields_regular h h₀ hw hw₀ Δ g μ c).odd
  have hn := (onePoint_field hw (Ward1.NN_cont Δ g μ c) (h.transport ..)).integrable hs
  have hn' := (onePoint_field hw₀ (Ward1.NN_cont Δ g μ c) (h₀.transport ..)).integrable hs
  have hv := (onePoint_field hw (Ward1.v2_cont g μ c) (h.second ..)).integrable hs
  have hv' := (onePoint_field hw₀ (Ward1.v2_cont g μ c) (h₀.second ..)).integrable hs
  have hq := (twoPoint_field hw h g μ c).integrable hi
  have hq' := (twoPoint_field hw₀ h₀ g μ c).integrable hi
  have hz : sourcePair 0 K = 0 := by simp [sourcePair]
  unfold localRhs localPart
  simp only [r,fields,Pi.sub_apply,mul_sub,integral_sub hn hn',integral_sub hv hv',
    hz,Pi.zero_apply,zero_mul,mul_zero,integral_zero]
  simp only [fields] at hp
  rw [← hp]
  have e := integral_sub hq hq'
  simp only [Function.uncurry] at e
  rw [e]
  ring

end
end ConformalPhi4.Limit
