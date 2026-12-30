import ConformalPhi4.Volume.PartialFibre

/-! Triple-strength domination on the occupied subset for marked steps. -/
open MeasureTheory Finset Filter
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}

theorem reg_scale_nine (A : D.Dynamics P ε) (X : Finset (Site a)) (φ : Sm) :
    (∏ x ∈ children P.L X, G 6 (9*P.κ) (down P.L ε φ) (lower P.L rep x)) ≤ reg P.κ X φ := by
  let Y := (children P.L X).image (lower P.L rep)
  let Z := X.image (upper rep)
  have hy : ∀ y ∈ Y, y.lev = 0 := by
    intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; rfl
  have hz : ∀ y ∈ Z, y.lev = 1 := upper_level _ _
  have hs : ∀ y ∈ Y, up (L := P.L) y ∈ Z := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [up_lower]
    exact mem_image_of_mem _ (mem_child_chart.mp hi)
  let v := restrictSmooth 6 (by decide) Z φ
  have he := (gradientEnergy_shrink P.odd A.S.rg.hσ hs hy hz (scalingDimension ε) v).trans
    (mul_le_mul_of_nonneg_left (energy_subset v _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hc : 9 * (P.L:ℝ)^(1-2*scalingDimension ε) ≤ 1 := by
    have hh : (P.L:ℝ)^(1-2*scalingDimension ε) ≤ (1024:ℝ)^(-(2/5):ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le P.L1.le (by
        unfold scalingDimension
        linarith [A.S.small.range.2] : 1-2*scalingDimension ε ≤ -(2/5))).trans
        (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [P.large]) (by norm_num))
    rw [show (1024:ℝ) = 4^(5:ℝ) by norm_num,← Real.rpow_mul (by norm_num),
      show (5:ℝ)* -(2/5) = -2 by ring,Real.rpow_neg (by norm_num),Real.rpow_two] at hh
    linarith
  have hn : 0 ≤ gradientEnergy v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs <;> first | exact le_rfl | exact sq_nonneg _
  have hk := P.κp
  have h : largeReg (9*P.κ) (shrinkField P.odd (scalingDimension ε) hs v) ≤ largeReg P.κ v := by
    unfold largeReg
    rw [Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 9*P.κ)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hk.le hn)]
  unfold v at h
  rw [shrinkField_restrictSmooth,largeReg_restrictSmooth,largeReg_restrictSmooth,
    prod_image (lower_inj reduce_rep).injOn,prod_image (upper_inj reduce_rep).injOn] at h
  exact h

lemma jr_cube_eq (A : D.Dynamics P ε) (Y : Finset (Site (a*P.L))) (ψ ζ : Sm) :
    let R := restrictSmooth 6 (by decide) (Y.image (lower P.L rep))
    jr A Y ψ ζ ^ 3 = jointReg (3*P.κ) (3*alpha A) (R ζ) (R ψ) := by
  intro R
  rw [jr_eq]
  simp only [R,jointReg,fluctReg,largeReg,mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat,mul_assoc]

variable (ha : 3 ≤ a) (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (81*P.κ) (81*P.κ'))
include ha law H

theorem jr_cube_integral {X : Finset (Site a)} {Y : Finset (Site (a*P.L))}
    (hy : Y ⊆ children P.L X) (φ : Sm) :
    let v := fun ζ => jr A Y (down P.L ε φ) ζ ^ 3
    Integrable v γ ∧ (∫ ζ, v ζ ∂γ) ≤ 2^Y.card * reg P.κ X φ := by
  intro v
  rw [show 81*P.κ = 27*(3*P.κ) by ring,show 81*P.κ' = 27*(3*P.κ') by ring] at H
  have h := periodic_B1 ha law H .joint (down P.L ε φ) Y
  have he : v = fun ζ => ∏ x ∈ Y, Mode.joint.reg 6 (3*P.κ)
      (fluctuationStrength P.L ε (3*P.κ')) (down P.L ε φ) ζ (lower P.L rep x) := by
    funext ζ
    simp only [v,jr,← prod_pow,Mode.reg,Freg,G,← Real.exp_nat_mul,mul_pow,alpha,
      fluctuationStrength,mul_assoc,Nat.cast_ofNat]
  rw [he]
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  simp only [Mode.cost,show 3*(3*P.κ) = 9*P.κ by ring]
  refine (prod_le_prod_of_subset_of_one_le hy (fun _ _ => (Real.exp_pos _).le)
    (fun x _ _ => ?_)).trans (reg_scale_nine A X φ)
  simpa [G] using G_le (by linarith [P.κp] : 0 ≤ 9*P.κ) (down P.L ε φ) (lower P.L rep x)

theorem jr_cube_line {X : Finset (Site a)} {Y : Finset (Site (a*P.L))}
    (hy : Y ⊆ children P.L X) (φ f : Sm) (s : ℝ) :
    ∃ b : Sm → ℝ, Integrable b γ ∧ ∀ ζ, ∀ t ∈ Metric.ball s 1,
      jr A Y (down P.L ε (φ+t • f)) ζ ^ 3 ≤ b ζ := by
  let R := restrictSmooth 6 (by decide) (Y.image (lower P.L rep))
  let x := R (down P.L ε φ)
  let y := R (down P.L ε f)
  let c := largeReg (3*P.κ) (x+(s-1) • y) + largeReg (3*P.κ) (x+(s+1) • y)
  refine ⟨_,(((jr_cube_integral ha law H hy (φ+(s-1) • f)).1.add
    (jr_cube_integral ha law H hy (φ+(s+1) • f)).1).const_mul c),fun ζ t ht => ?_⟩
  simp only [Pi.add_apply,jr_cube_eq,down_line,map_add,map_smul]
  exact joint_line (by linarith [P.κp] : 0 ≤ 3*P.κ) x y (R ζ) (by rwa [Metric.mem_ball,Real.dist_eq] at ht)

end
end ConformalPhi4.Volume
