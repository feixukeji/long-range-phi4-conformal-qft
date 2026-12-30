import ConformalQFT.TwistRootJoint

/-! The nine derivatives of a fine integral may be taken on twisted
lines. A common null set suffices for every point of the line. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN
open Volume (reg lower rep children down along inNoise Pol Activities)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

variable {a L : ℕ} [NeZero a] [NeZero L] {κ h ε p : ℝ}
    {φ f ζ : Sm} {X : Finset (Volume.Site a)} {γ : Measure Sm}

lemma full_line (hk : 0 ≤ κ) (hi : ∀ ψ, Integrable (full L ε κ X ψ) γ)
    (φ f : Sm) (s : ℝ) :
    ∃ u : Sm → ℝ, Integrable u γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1, full L ε κ X (φ+t • f) ζ ≤ u ζ := by
  let R := restrictSmooth 6 (by decide) ((children L X).image (lower L rep))
  let x := R (down L ε φ)
  let y := R (down L ε f)
  let c := largeReg κ (x+(s-1) • y) + largeReg κ (x+(s+1) • y)
  refine ⟨_,((hi (φ+(s-1) • f)).add (hi (φ+(s+1) • f))).const_mul c,fun ζ t ht => ?_⟩
  simp only [Pi.add_apply,full,joint_eq,Volume.down_line,map_add,map_smul]
  exact Volume.joint_line hk x y (R ζ) (by rwa [Metric.mem_ball,Real.dist_eq] at ht)

theorem jet_average (hk : 0 ≤ κ)
    (hγ : ∀ᵐ ζ ∂γ, twistedField (↑(a*L):ℝ) ζ)
    (hi : ∀ ψ, Integrable (full L ε κ X ψ) γ ∧ (∫ ζ, full L ε κ X ψ ζ ∂γ) ≤
      2^(children L X).card * reg κ X ψ)
    (G : Sm → Sm → ℂ) (hm : ∀ ψ, Measurable (G ψ)) (hb : 0 ≤ p)
    (hd : ∀ ψ, twistedField a ψ → ∀ f, Direction h X f →
      ∀ ζ, twistedField (↑(a*L):ℝ) ζ →
      let g := fun t : ℝ => G (ψ+t • f) ζ
      ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤ p * full L ε κ X ψ ζ) :
    JetBd h κ X (fun ψ => ∫ ζ, G ψ ζ ∂γ) (p * 2^(children L X).card) := by
  intro φ hp f hf
  obtain ⟨T,ht,hT,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hγ)
  let S := Tᶜ
  have hs (ζ) (hz : ζ ∈ S) : twistedField (↑(a*L):ℝ) ζ := by
    by_contra he
    exact hz (ht he)
  let g := fun ζ (t : ℝ) => S.indicator (G (φ+t • f)) ζ
  have h₁ (t) : Measurable fun ζ => g ζ t := (hm _).indicator hT.compl
  have h₂ (ζ) : ContDiff ℝ 9 (g ζ) := by
    by_cases hz : ζ ∈ S
    · simp only [g,Set.indicator_of_mem hz]; exact (hd φ hp f hf ζ (hs ζ hz)).1
    simp only [g,Set.indicator_of_notMem hz]; exact contDiff_const
  have h₃ (ζ t) : Jn 9 (g ζ) t ≤ p * full L ε κ X (φ+t • f) ζ := by
    by_cases hz : ζ ∈ S
    · have he := Jn_shift 9 (g ζ) t 0
      rw [add_zero] at he
      rw [← he]
      simp only [g,Set.indicator_of_mem hz,add_smul,← add_assoc]
      exact (hd _ (hf.line hp t) f hf ζ (hs ζ hz)).2
    simp only [g,Set.indicator_of_notMem hz,Jn_const,norm_zero]
    exact mul_nonneg hb (joint_pos ..).le
  have hdom (s : ℝ) : ∃ u : Sm → ℝ, Integrable u γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1,
      Jn 9 (g ζ) t ≤ u ζ := by
    obtain ⟨u,hu,hu'⟩ := full_line hk (fun ψ => (hi ψ).1) φ f s
    exact ⟨_,hu.const_mul p,fun ζ t ht => (h₃ ζ t).trans (mul_le_mul_of_nonneg_left (hu' _ _ ht) hb)⟩
  have heq : along (fun ψ => ∫ ζ, G ψ ζ ∂γ) φ f = fun t => ∫ ζ, g ζ t ∂γ := by
    funext t
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show γ {ζ | ¬ ζ ∈ S} = 0 by simpa [S])] with ζ hz
    exact (Set.indicator_of_mem hz _).symm
  rw [heq]
  obtain ⟨hi',he⟩ := hi φ
  refine ⟨(iter_integral h₁ h₂ hdom).1,(Jn_integral_le h₁ h₂ hdom 0 (hi'.const_mul p)
    (fun ζ => by simpa only [zero_smul,add_zero] using h₃ ζ 0)).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left he hb

lemma shifted_jet (ho : Odd L) (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (hκ : 0 < κ)
    (hp : twistedField a φ) (hf : Direction h X f) (hz : twistedField (↑(a*L):ℝ) ζ)
    {K : Activities (a*L)} {k : Pol (a*L) ℝ} (hk : ∀ Y, JetBd h κ Y (K Y) (k Y))
    (hn : ∀ Y, 0 ≤ k Y) {Y : Finset (Volume.Site (a*L))} (hy : Y ⊆ children L X) :
    let g := fun t : ℝ => inNoise (L := L) ε (φ+t • f) K Y ζ
    ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤ k Y * joint L κ (fluctuationStrength L ε κ) Y (down L ε φ) ζ := by
  intro g
  have heq : g = along (K Y) (down L ε φ+ζ) (down L ε f) := by
    funext t; simp only [g,inNoise,along,Volume.down_line,add_right_comm _ ζ]
  rw [heq]
  have hh := add_twisted (down_twisted ho.pos ε hp) hz
  obtain ⟨h₁,h₂⟩ := hk Y _ hh _ ((hf.down ho he).subset hy)
  have ha : 0 ≤ fluctuationStrength L ε κ := by unfold fluctuationStrength; positivity
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left (joint_large hκ.le ha Y hh) (hn Y))⟩

end
end ConformalQFT.Lattice.Mesh.Quotient
