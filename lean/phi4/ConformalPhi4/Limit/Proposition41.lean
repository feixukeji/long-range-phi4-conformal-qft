import ConformalPhi4.Limit.Tests

/-! 命题 4.1。固定两个截断先去体积，随后联合取极限。
一致性对共同紧支、任意阶偏导有公共界的全族成立。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
open Abstract (lap HasExp)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ R M T t K B : ℝ} {A : D.Dynamics P ε} {n m : ℕ} {f k : Test}

lemma lap_near {v : Law} (hv : HasExp v)
    (hb : ∀ h : Test, BoundedTest R (M+1) h → lap v h ≤ B)
    (hf : BoundedTest R M f) (hk : BoundedTest R M k)
    (ht : 0 < t) (ht' : t ≤ 1) (he : Near t f k) :
    lap v f - lap v k ≤ t * B := by
  let u := k + t⁻¹ • (f-k)
  have hu := extrapolate hf hk ht he
  have hi := hv _ hf.compact
  have hj := hv _ hk.compact
  have hh : Integrable (fun φ => Real.exp (φ u)) v := hv _ hu.compact
  have h (φ : Field R3) : Real.exp (φ f) ≤
      (1-t)*Real.exp (φ k) + t*Real.exp (φ u) := by
    have hx := convexOn_exp.2 (Set.mem_univ (φ k)) (Set.mem_univ (φ u))
      (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hx
    have eq : (1-t) * φ k + t * φ u = φ f := by
      rw [show φ u = φ k + t⁻¹ * (φ f - φ k) by simp [u]]
      field_simp; ring
    rw [eq] at hx
    exact hx
  have H := integral_mono hi ((hj.const_mul (1-t)).add (hh.const_mul t)) h
  simp only [Pi.add_apply,integral_add (hj.const_mul (1-t)) (hh.const_mul t),integral_const_mul] at H
  change lap v f ≤ (1-t) * lap v k + t * lap v u at H
  have hn : 0 ≤ lap v k := integral_nonneg fun _ => (Real.exp_pos _).le
  linarith only [H,mul_le_mul_of_nonneg_left (show lap v u ≤ B from hb _ hu) ht.le,
    mul_nonneg ht.le hn]

def FamilyLimit (A : D.Dynamics P ε) (Z : Test → ℝ) :=
  ∀ f : Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∃ l : ℕ,
    ∀ (g μ : ℝ), A.Critical g μ → 0 < g → ∀ n ≥ l, ∀ m ≥ l,
    ∀ u : ℕ → Law, (∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (u q)) →
      |volTransform u f - Z f| < δ

def FamilyBound (A : D.Dynamics P ε) (R M B : ℝ) :=
  ∀ (g μ : ℝ), A.Critical g μ → 0 < g → ∀ (n m : ℕ) (u : ℕ → Law),
    (∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (u q)) →
    ∀ f : Test, BoundedTest R M f → 1 ≤ volTransform u f ∧ volTransform u f ≤ B

variable {Z : Test → ℝ}

lemma FamilyLimit.tendsto (h : FamilyLimit A Z) (hc : A.Critical g μ) (hg : 0 < g)
    {u : ℕ → ℕ → ℕ → Law}
    (hu : ∀ n m q, D.IsCut (scalingDimension ε) g μ P.L n m q (u n m q))
    (hf : HasCompactSupport f) :
    Tendsto (fun i : ℕ × ℕ => volTransform (u i.1 i.2) f) atTop (𝓝 (Z f)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨l,hl⟩ := h _ hf δ hδ
  exact eventually_atTop.mpr ⟨(l,l),fun i hi => by
    rw [Real.dist_eq]; exact hl _ _ hc hg _ hi.1 _ hi.2 _ (hu _ _)⟩

lemma FamilyBound.near (h : FamilyBound A R (M+1) B) (hs : SingleFormula D P ε)
    (hc : A.Critical g μ) (hg : 0 < g)
    {u : ℕ → Law} (hu : ∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (u q))
    (hf : BoundedTest R M f) (hk : BoundedTest R M k)
    (ht : 0 < t) (ht' : t ≤ 1) (he : Near t f k) :
    |volTransform u f - volTransform u k| ≤ t * B := by
  obtain ⟨v,_,_,hv,hz,_⟩ := volume_limit hs hc hg hu
  have hb (p : Test) (hp : BoundedTest R (M+1) p) : lap v p ≤ B := by
    rw [hz p hp.compact]
    exact (h _ _ hc hg _ _ u hu p hp).2
  rw [← hz _ hf.compact,← hz _ hk.compact,abs_sub_le_iff]
  exact ⟨lap_near hv hb hf hk ht ht' he,lap_near hv hb hk hf ht ht' he.symm⟩

lemma FamilyLimit.near (h : FamilyLimit A Z) (hb : FamilyBound A R (M+1) B)
    (hs : SingleFormula D P ε) (hf : BoundedTest R M f) (hk : BoundedTest R M k)
    (ht : 0 < t) (ht' : t ≤ 1) (he : Near t f k) : |Z f - Z k| ≤ t * B := by
  obtain ⟨⟨⟨g,μ⟩,hc,hg⟩⟩ := uv_nonempty A
  choose u hu using fun (n m q) => D.exists_cut (scalingDimension ε) P.odd.pos hg μ n m q
  exact le_of_tendsto ((h.tendsto hc hg hu hf.compact).sub
    (h.tendsto hc hg hu hk.compact)).abs (Eventually.of_forall fun p =>
      hb.near hs hc hg (hu p.1 p.2) hf hk ht ht' he)

theorem FamilyLimit.uniform (h : FamilyLimit A Z)
    (hb : ∀ R M : ℝ, 0 ≤ M → ∃ B, FamilyBound A R M B) (hs : SingleFormula D P ε)
    {S : Set Test} (hS : Tests S) (δ : ℝ) (hδ : 0 < δ) :
    ∃ l : ℕ, ∀ (g μ : ℝ), A.Critical g μ → 0 < g → ∀ n ≥ l, ∀ m ≥ l,
      ∀ u : ℕ → Law, (∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (u q)) →
      ∀ f ∈ S, |volTransform u f - Z f| < δ := by
  obtain ⟨R,M,hM,hb'⟩ := hS.bounds
  obtain ⟨B,hB⟩ := hb R (M+1) (by positivity)
  let t := min 1 (δ/4 / (|B|+1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have htb : t*B ≤ δ/4 := (mul_le_mul_of_nonneg_left
    ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) ht.le).trans
      ((le_div_iff₀ (by positivity : 0 < |B|+1)).mp (min_le_right _ _))
  obtain ⟨s,hsub,hnet⟩ := test_net hM hb' ht
  choose! L hL using fun k (hk : k ∈ s) => h k (hb' k (hsub k hk)).1.compact
    (δ/2) (half_pos hδ)
  refine ⟨s.sup L,fun g μ hc hg n hn m hm u hu f hf => ?_⟩
  obtain ⟨k,hk,he⟩ := hnet f hf
  have hl := Finset.le_sup (f := L) hk
  have h₁ := (hB.near hs hc hg hu (hb' f hf).1 (hb' k (hsub _ hk)).1 ht ht' he).trans htb
  have h₂ := (h.near hB hs (hb' k (hsub _ hk)).1 (hb' f hf).1 ht ht' he.symm).trans htb
  have h₃ := hL k hk g μ hc hg n (hl.trans hn) m (hl.trans hm) u hu
  refine (abs_sub_le _ (volTransform u k) _).trans_lt ?_
  linarith only [h₁,h₂,h₃,abs_sub_le (volTransform u k) (Z k) (Z f)]

theorem Input.proposition41 (h : Input D P) (hm : MarkInput D P K) (hK : 0 ≤ K)
    (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∃ Z : Test → ℝ,
      (∀ R M : ℝ, 0 ≤ M → ∃ B, FamilyBound A R M B) ∧ FamilyLimit A Z ∧
      (∀ S, Tests S → ∀ δ > (0:ℝ), ∃ l : ℕ, ∀ (g μ : ℝ), A.Critical g μ → 0 < g →
        ∀ n ≥ l, ∀ m ≥ l, ∀ u : ℕ → Law,
          (∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (u q)) →
          ∀ f ∈ S, |volTransform u f - Z f| < δ) ∧
      ∀ (g μ : ℝ), A.Critical g μ → 0 < g → ∀ (n m : ℕ) (u : ℕ → Law),
        (∀ q, D.IsCut (scalingDimension ε) g μ P.L n m q (u q)) →
        LaplaceLimit u atTop (volTransform u) := by
  filter_upwards [h.joint_laplace hm hK hl hw hw',h.uniform_laplace hm hK hl hw hw',h.single]
    with ε hZ hb hs
  intro A
  obtain ⟨Z,hz⟩ := hZ A
  have hu : FamilyLimit A Z := hz
  exact ⟨Z,hb A,hu,fun _ h => hu.uniform (hb A) hs h,fun _ _ hc hg _ _ _ h =>
    cut_moments hs hc hg h⟩

end
end ConformalPhi4.Limit
