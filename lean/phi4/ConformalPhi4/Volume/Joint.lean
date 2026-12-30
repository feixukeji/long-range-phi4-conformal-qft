import ConformalPhi4.Volume.LocalJet

/-! A joint regulator on the full fibre. Interpolation between endpoints
supplies one integrable dominating function for the entire unit interval. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}

def jr (A : D.Dynamics P ε) (Y : Finset (Site (a*P.L))) (ψ ζ : Sm) :=
  ∏ x ∈ Y, Mode.joint.reg 6 P.κ (alpha A) ψ ζ (lower P.L rep x)

def wholeReg (A : D.Dynamics P ε) (X : Finset (Site a)) (φ ζ : Sm) :=
  jr A (children P.L X) (down P.L ε φ) ζ

lemma jr_eq (A : D.Dynamics P ε) (Y : Finset (Site (a*P.L))) (ψ ζ : Sm) :
    let R := restrictSmooth 6 (by decide) (Y.image (lower P.L rep))
    jr A Y ψ ζ = jointReg P.κ (alpha A) (R ζ) (R ψ) := by
  intro R
  unfold R jr
  rw [jointReg,← map_add,fluct_prod,largeReg_restrictSmooth,largeReg_restrictSmooth,
    ← prod_mul_distrib,← prod_mul_distrib,prod_image (lower_inj reduce_rep).injOn]
  rfl

omit [NeZero a] [NeZero P.L] in
lemma jr_one (A : D.Dynamics P ε) (x : Blk) (ψ ζ : Sm) :
    G 6 P.κ (ζ+ψ) x ≤ Mode.joint.reg 6 P.κ (alpha A) ψ ζ x := by
  have hh (ξ : Sm) : 1 ≤ G 6 P.κ ξ x := by simpa [G] using G_le P.κp.le ξ x
  have ht : 1 ≤ Real.exp (alpha A * qI x LinearMap.id ζ) :=
    Real.one_le_exp (mul_nonneg A.alpha_nonneg (integral_nonneg fun _ => sq_nonneg _))
  exact (le_mul_of_one_le_right (zero_le_one.trans (hh (ζ+ψ))) (hh ψ)).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans (hh _)) (zero_le_one.trans (hh _)))
      (one_le_mul_of_one_le_of_one_le (hh ζ) ht))

omit [NeZero a] [NeZero P.L] in
lemma jr_unit (A : D.Dynamics P ε) (x : Blk) (ψ ζ : Sm) :
    1 ≤ Mode.joint.reg 6 P.κ (alpha A) ψ ζ x :=
  (show 1 ≤ G 6 P.κ (ζ+ψ) x by simpa [G] using G_le P.κp.le (ζ+ψ) x).trans (jr_one A x ψ ζ)

omit [NeZero a] [NeZero P.L] in
lemma jr_pos (A : D.Dynamics P ε) (Y : Finset (Site (a*P.L))) (ψ ζ : Sm) :
    0 < jr A Y ψ ζ := prod_pos fun _ _ => Mode.reg_pos ..

omit [NeZero a] [NeZero P.L] in
lemma jr_mono (A : D.Dynamics P ε) {X Y : Finset (Site (a*P.L))} (hs : X ⊆ Y) (ψ ζ : Sm) :
    jr A X ψ ζ ≤ jr A Y ψ ζ :=
  prod_le_prod_of_subset_of_one_le hs (fun _ _ => (Mode.reg_pos ..).le)
    (fun _ _ _ => jr_unit A _ _ _)

lemma jr_large (A : D.Dynamics P ε) (Y : Finset (Site (a*P.L))) {ψ ζ : Sm}
    (hp : ψ+ζ ∈ periodicSet (↑(a*P.L):ℝ)) :
    reg P.κ Y (ψ+ζ) ≤ jr A Y ψ ζ := by
  refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun x _ => ?_
  rw [← G_periodic hp (residue_lower reduce_rep x),add_comm ψ]
  exact jr_one _ _ _ _

lemma positive_large {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {κ : ℝ}
    (hk : 0 ≤ κ) (x : BMS.Field σ hσ X) : 1 ≤ largeReg κ x :=
  Real.one_le_exp (mul_nonneg hk (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split <;> simp))

lemma joint_line {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {κ α : ℝ} (hk : 0 ≤ κ)
    (x f z : BMS.Field σ hσ X) {s t : ℝ} (ht : |t-s| < 1) :
    jointReg κ α z (x+t • f) ≤
      (largeReg κ (x+(s-1) • f) + largeReg κ (x+(s+1) • f)) *
      (jointReg κ α z (x+(s-1) • f) + jointReg κ α z (x+(s+1) • f)) := by
  have hl := largeReg_line hk (z+x) f ht
  simp only [add_assoc] at hl
  have ht' := largeReg_line hk x f ht
  have hf : 0 ≤ fluctReg κ α z := by unfold fluctReg largeReg; positivity
  have hh (u) : largeReg κ (z+u) ≤ largeReg κ (z+u) * largeReg κ u :=
    le_mul_of_one_le_right (Real.exp_pos _).le (positive_large hk _)
  unfold jointReg
  rw [← add_mul,← mul_assoc,mul_comm (largeReg κ (z+_))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ht' (hl.trans (add_le_add (hh _) (hh _)))
    (Real.exp_pos _).le (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) hf

variable (ha : 3 ≤ a) (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (27*P.κ) (27*P.κ'))
include ha law H

theorem wholeReg_integral (X : Finset (Site a)) (φ : Sm) :
    Integrable (wholeReg A X φ) γ ∧ (∫ ζ, wholeReg A X φ ζ ∂γ) ≤
      2^(children P.L X).card * reg P.κ X φ := by
  have h := periodic_B1 ha law H .joint (down P.L ε φ) (children P.L X)
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact (prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ => G_le (by linarith [P.κp] : 3*P.κ ≤ 6*P.κ) _ _)).trans (reg_scale_six A X φ)

theorem wholeReg_line (X : Finset (Site a)) (φ f : Sm) (s : ℝ) :
    ∃ b : Sm → ℝ, Integrable b γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1,
      wholeReg A X (φ+t • f) ζ ≤ b ζ := by
  let R := restrictSmooth 6 (by decide) ((children P.L X).image (lower P.L rep))
  let x := R (down P.L ε φ)
  let y := R (down P.L ε f)
  let c := largeReg P.κ (x+(s-1) • y) + largeReg P.κ (x+(s+1) • y)
  refine ⟨_,(((wholeReg_integral ha law H X (φ+(s-1) • f)).1.add
    (wholeReg_integral ha law H X (φ+(s+1) • f)).1).const_mul c),fun ζ t ht => ?_⟩
  simp only [Pi.add_apply,wholeReg,jr_eq,down_line,map_add,map_smul]
  exact joint_line P.κp.le x y (R ζ) (by rwa [Metric.mem_ball,Real.dist_eq] at ht)

end
end ConformalPhi4.Volume
