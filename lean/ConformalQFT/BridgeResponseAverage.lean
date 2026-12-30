import ConformalQFT.BridgeMark

/-! Cubic domination on the occupied sites. The bound includes absolute
integrability, used when separating the one-mark term. -/
namespace ConformalQFT.Lattice.Bridge.Response
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN
open DCutoff (periodicSet measurable_periodicSet)
open Volume (JetBd Direction CubeBound jr reg down lower rep children along Mode G Freg alpha)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
attribute [local instance high] siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) {a : ℕ} [NeZero a] [NeZero P.L]
  {γ : Measure Sm} (law : GoodLaw A J a γ)
  {X : Finset (Volume.Site a)} {Y : Finset (Volume.Site (a*P.L))}
  (hy : Y ⊆ children P.L X)
include law hy

lemma cube_integral (φ : Sm) :
    let v := fun ζ => jr A Y (down P.L ε φ) ζ ^ 3
    Integrable v γ ∧ (∫ ζ, v ζ ∂γ) ≤ 2^Y.card * reg P.κ X φ := by
  intro v
  have h := law.2.2.2 .joint (down P.L ε φ) Y
  have he : v = fun ζ => ∏ x ∈ Y, Mode.joint.reg 6 (3*P.κ)
      (fluctuationStrength P.L ε (3*P.κ')) (down P.L ε φ) ζ (lower P.L rep x) := by
    funext ζ
    simp only [v,jr,← prod_pow,Mode.reg,Freg,G,← Real.exp_nat_mul,mul_pow,alpha,
      fluctuationStrength,mul_assoc,Nat.cast_ofNat]
  rw [he]
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  simp only [Mode.cost,show 3*(3*P.κ) = 9*P.κ by ring]
  refine (prod_le_prod_of_subset_of_one_le hy (fun _ _ => (Real.exp_pos _).le)
    (fun x _ _ => ?_)).trans (Volume.reg_scale_nine A X φ)
  simpa [G] using Volume.G_le (by linarith [P.κp] : 0 ≤ 9*P.κ) (down P.L ε φ) (lower P.L rep x)

lemma cube_line (φ f : Sm) (s : ℝ) :
    ∃ b : Sm → ℝ, Integrable b γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1,
      jr A Y (down P.L ε (φ+t • f)) ζ ^ 3 ≤ b ζ := by
  let R := restrictSmooth 6 (by decide) (Y.image (lower P.L rep))
  let x := R (down P.L ε φ)
  let y := R (down P.L ε f)
  let c := largeReg (3*P.κ) (x+(s-1) • y) + largeReg (3*P.κ) (x+(s+1) • y)
  refine ⟨_,(((cube_integral A J law hy (φ+(s-1) • f)).1.add
    (cube_integral A J law hy (φ+(s+1) • f)).1).const_mul c),fun ζ t ht => ?_⟩
  simp only [Pi.add_apply,Volume.jr_cube_eq,Volume.down_line,map_add,map_smul]
  exact Volume.joint_line (by linarith [P.κp] : 0 ≤ 3*P.κ) x y (R ζ)
    (by rwa [Metric.mem_ball,Real.dist_eq] at ht)

theorem average {b : ℝ} {r : Sm → ℝ} (hr : CubeBound γ r) (F : Sm → Sm → ℂ)
    (hm : ∀ ψ, Measurable (F ψ)) (hb : 0 ≤ b)
    (hd : ∀ ψ ∈ periodicSet a, ∀ f, Direction A.S.rg.h X f →
      ∀ ζ ∈ periodicSet (↑(a*P.L):ℝ),
      let g := fun t : ℝ => F (ψ+t • f) ζ
      ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤ b * (r ζ * jr A Y (down P.L ε ψ) ζ ^ 2)) :
    (∀ ψ ∈ periodicSet a, Integrable (F ψ) γ) ∧
    JetBd A.S.rg.h P.κ X (fun ψ => ∫ ζ, F ψ ζ ∂γ) (b * (3*2^Y.card)) := by
  let S := periodicSet (↑(a*P.L):ℝ)
  have hγ : ∀ᵐ ζ ∂γ, ζ ∈ S := by unfold S; rw [Nat.cast_mul]; exact law.1.2.2.2.2
  have hpow (ζ ψ) : r ζ * jr A Y (down P.L ε ψ) ζ ^ 2 ≤
      r ζ^3 + jr A Y (down P.L ε ψ) ζ ^ 3 :=
    Volume.cubic_bound (zero_le_one.trans (hr.lower ζ)) (Volume.jr_pos ..).le
  constructor
  · intro ψ hp
    refine ((hr.finite.add (cube_integral A J law hy ψ).1).const_mul b).mono'
      (hm ψ).aestronglyMeasurable ?_
    filter_upwards [hγ] with ζ hz
    have hv := (norm_le_Jn 9 _ 0).trans (hd ψ hp 0 (Direction.zero (Volume.h_pos A).le X) ζ hz).2
    simpa only [zero_smul,add_zero,Pi.add_apply] using
      hv.trans (mul_le_mul_of_nonneg_left (hpow ζ ψ) hb)
  intro φ hp f hf
  let g := fun ζ (t : ℝ) => S.indicator (F (φ+t • f)) ζ
  have h₁ (t) : Measurable fun ζ => g ζ t := (hm _).indicator (measurable_periodicSet _)
  have h₂ (ζ) : ContDiff ℝ 9 (g ζ) := by
    by_cases hz : ζ ∈ S
    · simp only [g,Set.indicator_of_mem hz]; exact (hd φ hp f hf ζ hz).1
    simp only [g,Set.indicator_of_notMem hz]; exact contDiff_const
  have h₃ (ζ t) : Jn 9 (g ζ) t ≤ b * (r ζ^3 + jr A Y (down P.L ε (φ+t • f)) ζ ^ 3) := by
    by_cases hz : ζ ∈ S
    · have he := Jn_shift 9 (g ζ) t 0
      rw [add_zero] at he
      rw [← he]
      simp only [g,Set.indicator_of_mem hz,add_smul,← add_assoc]
      exact (hd _ (hf.line hp t) f hf ζ hz).2.trans (mul_le_mul_of_nonneg_left (hpow _ _) hb)
    simp only [g,Set.indicator_of_notMem hz,Jn_const,norm_zero]
    exact mul_nonneg hb (add_nonneg (pow_nonneg (zero_le_one.trans (hr.lower ζ)) _)
      (pow_nonneg (Volume.jr_pos ..).le _))
  have hdom (s : ℝ) : ∃ u : Sm → ℝ, Integrable u γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1,
      Jn 9 (g ζ) t ≤ u ζ := by
    obtain ⟨u,hu,hu'⟩ := cube_line A J law hy φ f s
    exact ⟨_,(hr.finite.add hu).const_mul b,fun ζ t ht => (h₃ ζ t).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hu' _ _ ht)) hb)⟩
  have heq : along (fun ψ => ∫ ζ, F ψ ζ ∂γ) φ f = fun t => ∫ ζ, g ζ t ∂γ := by
    funext t
    refine integral_congr_ae ?_
    filter_upwards [hγ] with ζ hz
    exact (Set.indicator_of_mem hz _).symm
  rw [heq]
  obtain ⟨hi,he⟩ := cube_integral A J law hy φ
  refine ⟨(iter_integral h₁ h₂ hdom).1,(Jn_integral_le h₁ h₂ hdom 0 ((hr.finite.add hi).const_mul b)
    (fun ζ => by simpa only [Pi.add_apply,zero_smul,add_zero] using h₃ ζ 0)).trans ?_⟩
  rw [integral_const_mul,Pi.add_def,integral_add hr.finite hi,mul_assoc b,mul_assoc (3:ℝ)]
  refine mul_le_mul_of_nonneg_left ((add_le_add hr.bound he).trans ?_) hb
  have hu : 1 ≤ reg P.κ X φ := one_le_prod (fun i _ => Volume.siteG_one P.κp.le φ i)
  linarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := Y.card) (one_le_two (α := ℝ))) hu]

end
end ConformalQFT.Lattice.Bridge.Response
