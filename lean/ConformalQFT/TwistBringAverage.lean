import ConformalQFT.TwistBringTriple

/-! A single cubic majorant suffices both for integrability of a family
and for differentiating its integral on every twisted line. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (along reg down rep lower CubeBound)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

variable {a L : ℕ} [NeZero a] [NeZero L] {κ h ε b : ℝ}
    {X : Finset (Volume.Site a)} {Y : Finset (Volume.Site (a*L))}
    {γ : Measure Sm} {r : Sm → ℝ}

lemma cube_line (hk : 0 < κ)
    (hi : ∀ ψ, Integrable (fun ζ => jr L ε κ Y ψ ζ ^ 3) γ) (φ f : Sm) (s : ℝ) :
    ∃ u : Sm → ℝ, Integrable u γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1, jr L ε κ Y (φ+t • f) ζ ^ 3 ≤ u ζ := by
  let R := restrictSmooth 6 (by decide) (Y.image (lower L (rep (a := a))))
  let x := R (down L ε φ)
  let y := R (down L ε f)
  let c := largeReg (3*κ) (x+(s-1) • y) + largeReg (3*κ) (x+(s+1) • y)
  refine ⟨_,((hi (φ+(s-1) • f)).add (hi (φ+(s+1) • f))).const_mul c,fun ζ t ht => ?_⟩
  simp only [Pi.add_apply,jr_pow,Nat.cast_ofNat]
  simp only [jr,joint_eq,Volume.down_line,map_add,map_smul]
  exact Volume.joint_line (by positivity : 0 ≤ 3*κ) x y (R ζ)
    (by rwa [Metric.mem_ball,Real.dist_eq] at ht)

theorem average (hk : 0 < κ) (hh : 0 < h)
    (hγ : ∀ᵐ ζ ∂γ, twistedField (↑(a*L):ℝ) ζ)
    (hi : ∀ ψ, Integrable (fun ζ => jr L ε κ Y ψ ζ ^ 3) γ ∧
      (∫ ζ, jr L ε κ Y ψ ζ ^ 3 ∂γ) ≤ 2^Y.card * reg κ X ψ)
    (hr : CubeBound γ r) (G : Sm → Sm → ℂ) (hm : ∀ ψ, Measurable (G ψ)) (hb : 0 ≤ b)
    (hd : ∀ ψ, twistedField a ψ → ∀ f, Direction h X f →
      ∀ ζ, twistedField (↑(a*L):ℝ) ζ →
      let g := fun t : ℝ => G (ψ+t • f) ζ
      ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤ b * (r ζ * jr L ε κ Y ψ ζ ^ 2)) :
    (∀ ψ, twistedField a ψ → Integrable (G ψ) γ) ∧
    JetBd h κ X (fun ψ => ∫ ζ, G ψ ζ ∂γ) (b * (3*2^Y.card)) := by
  have hpow (ζ ψ) : r ζ * jr L ε κ Y ψ ζ ^ 2 ≤ r ζ^3 + jr L ε κ Y ψ ζ ^ 3 :=
    Volume.cubic_bound (zero_le_one.trans (hr.lower ζ)) (jr_pos ..).le
  constructor
  · intro ψ hp
    have hf : Direction h X 0 := ⟨twisted_zero _,fun _ _ => by simpa using hh.le⟩
    refine ((hr.finite.add (hi ψ).1).const_mul b).mono' (hm ψ).aestronglyMeasurable ?_
    filter_upwards [hγ] with ζ hz
    have hv := (norm_le_Jn 9 _ 0).trans (hd ψ hp 0 hf ζ hz).2
    simpa only [zero_smul,add_zero,Pi.add_apply] using
      hv.trans (mul_le_mul_of_nonneg_left (hpow ζ ψ) hb)
  intro φ hp f hf
  obtain ⟨T,ht,hT,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hγ)
  let E := Tᶜ
  have hs (ζ) (hz : ζ ∈ E) : twistedField (↑(a*L):ℝ) ζ := by
    by_contra he
    exact hz (ht he)
  let g := fun ζ (t : ℝ) => E.indicator (G (φ+t • f)) ζ
  have h₁ (t) : Measurable fun ζ => g ζ t := (hm _).indicator hT.compl
  have h₂ (ζ) : ContDiff ℝ 9 (g ζ) := by
    by_cases hz : ζ ∈ E
    · simp only [g,Set.indicator_of_mem hz]; exact (hd φ hp f hf ζ (hs ζ hz)).1
    simp only [g,Set.indicator_of_notMem hz]; exact contDiff_const
  have h₃ (ζ t) : Jn 9 (g ζ) t ≤ b * (r ζ^3 + jr L ε κ Y (φ+t • f) ζ ^ 3) := by
    by_cases hz : ζ ∈ E
    · have he := Jn_shift 9 (g ζ) t 0
      rw [add_zero] at he
      rw [← he]
      simp only [g,Set.indicator_of_mem hz,add_smul,← add_assoc]
      exact (hd _ (hf.line hp t) f hf ζ (hs ζ hz)).2.trans
        (mul_le_mul_of_nonneg_left (hpow _ _) hb)
    simp only [g,Set.indicator_of_notMem hz,Jn_const,norm_zero]
    exact mul_nonneg hb (add_nonneg (pow_nonneg (zero_le_one.trans (hr.lower ζ)) _)
      (pow_nonneg (jr_pos ..).le _))
  have hdom (s : ℝ) : ∃ u : Sm → ℝ, Integrable u γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1,
      Jn 9 (g ζ) t ≤ u ζ := by
    obtain ⟨u,hu,hu'⟩ := cube_line hk (fun ψ => (hi ψ).1) φ f s
    exact ⟨_,(hr.finite.add hu).const_mul b,fun ζ t ht => (h₃ ζ t).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hu' _ _ ht)) hb)⟩
  have heq : along (fun ψ => ∫ ζ, G ψ ζ ∂γ) φ f = fun t => ∫ ζ, g ζ t ∂γ := by
    funext t
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show γ {ζ | ¬ ζ ∈ E} = 0 by simpa [E])] with ζ hz
    exact (Set.indicator_of_mem hz _).symm
  rw [heq]
  obtain ⟨hi',he⟩ := hi φ
  refine ⟨(iter_integral h₁ h₂ hdom).1,(Jn_integral_le h₁ h₂ hdom 0 ((hr.finite.add hi').const_mul b)
    (fun ζ => by simpa only [Pi.add_apply,zero_smul,add_zero] using h₃ ζ 0)).trans ?_⟩
  rw [integral_const_mul,Pi.add_def,integral_add hr.finite hi',mul_assoc b,mul_assoc (3:ℝ)]
  refine mul_le_mul_of_nonneg_left ((add_le_add hr.bound he).trans ?_) hb
  have hu : 1 ≤ reg κ X φ := one_le_prod (fun i _ => Volume.siteG_one hk.le φ i)
  linarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := Y.card) (one_le_two (α := ℝ))) hu]

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
