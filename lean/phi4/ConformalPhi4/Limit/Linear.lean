import ConformalPhi4.Limit.Weighted

/-! 实线性。有源输入的三条仿射直线共用背景、抽取与真空因子。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Polymer Reblock Ins Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} {Z : Finset Blk} {j : E3 → ℝ}
  {a b : ℝ} {w u v : Center A}

def loaded (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (j : E3 → ℝ)
    (w : Center A) : Data A := corner A g μ n j w.val 0 1 0

lemma loaded_value (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (j : E3 → ℝ)
    (w : Center A) (hz : IsPoly P.L 1 Z) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z) :
    let U := A.input g μ n
    let F₀ := stepF₀ P.L ε A.J.D.cov A.J.M.P U
    let F₁ := stepF₁ P.L ε A.J.D.cov A.J.M.P U
    loaded A g μ n j w Z φ = finiteStep P.L A.J.M.P (nb Z)
      (fineWeight P.odd ε A.J.D.cov U.g U.m φ) (colored A g μ n φ j w.val) (noiseP A g μ n φ)
      (fun W l => if hl : l ∈ Z then F₀ W l + F₁ W l (restrictField (singleton_subset_iff.mpr hl) φ)
          else 0) (fun l => ∑ W ∈ sm P.L l, F₀ W l) Z := by
  simp only [loaded,corner,if_pos hz,one_mul,zero_mul,add_zero]
  congr 1
  funext X ζ
  unfold colored pulled
  split
  · rfl
  · simp

lemma colored_affine (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (j : E3 → ℝ)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z) (hab : a+b = 1) (hw : w = a • u + b • v)
    (ζ : Sm) (X : Finset Blk) :
    let F := fun x : Center A => colored A g μ n φ j x.val X ζ
    Comb (origin 0 ∈ X) (a:ℂ) (b:ℂ) (F w) (F u) (F v) := by
  intro F
  have e : (a:ℂ) + (b:ℂ) = 1 := by exact_mod_cast hab
  unfold F colored pulled
  split
  · constructor
    · intro _
      rw [hw]
      simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
      linear_combination -(A.bulkInput g μ n X _) * e
    · intro hn
      simp [(Anchored.spec w).anchor X hn,(Anchored.spec u).anchor X hn,(Anchored.spec v).anchor X hn]
  · simp [Comb]

set_option maxHeartbeats 800000 in
lemma fluct_affine (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (n : ℕ) (hj : Ward1.BC j)
    (hz : IsPoly P.L 1 Z) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z)
    (hab : a+b = 1) (hw : w = a • u + b • v) (Y : Finset Blk) :
    let U := A.input g μ n
    let F := fun x : Center A => fluctStep P.L A.J.M.P (kids P.L (nb Z))
      (fineWeight P.odd ε A.J.D.cov U.g U.m φ) (colored A g μ n φ j x.val)
      (noiseP A g μ n φ) Y
    Comb (up (L := P.L) (origin 0) ∈ Y) (a:ℂ) (b:ℂ) (F w) (F u) (F v) := by
  dsimp only
  unfold fluctStep 𝒮 Extraction.act
  refine Comb.sum fun S hS => ?_
  unfold wgt
  split
  next ho =>
    refine Comb.mul_right ?_ _
    simp only [Pi.mul_apply,Finset.prod_apply]
    refine Comb.integral (fun ζ => ?_) (colored_integrable hc he n hz φ ho hj u)
      (colored_integrable hc he n hz φ ho hj v)
    refine Comb.mul_right (Comb.prod_affine (tch_refl P.odd.pos) ho.1
      (by exact_mod_cast hab) (colored_affine A g μ n j φ hab hw ζ) ?_) _
    intro h
    rw [← (mem_filter.mp hS).2]
    exact mem_supp_cl (mem_union_left _ h)
  · exact Comb.zero

lemma loaded_affine (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (n : ℕ) (hj : Ward1.BC j)
    (hab : a+b = 1) (hw : w = a • u + b • v) :
    loaded A g μ n j w = a • loaded A g μ n j u + b • loaded A g μ n j v := by
  funext Z φ
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  by_cases hz : IsPoly P.L 1 Z
  swap
  · simp [loaded,corner,hz]
  have e : (a:ℂ) + (b:ℂ) = 1 := by exact_mod_cast hab
  have h : Comb (up (L := P.L) (origin 0) ∈ Z) (a:ℂ) (b:ℂ)
      (loaded A g μ n j w Z φ) (loaded A g μ n j u Z φ) (loaded A g μ n j v Z φ) := by
    simp only [loaded_value _ _ _ _ _ _ hz,finiteStep]
    exact Comb.mul_left (Comb.extr_affine (tch_refl P.odd.pos) e
      (fluct_affine hc he n hj hz φ hab hw) _ _ _ _ _ _) _
  by_cases hy : up (L := P.L) (origin 0) ∈ Z
  · exact h.1 hy
  · rw [← (h.2 hy).1,← (h.2 hy).2,← add_mul,e,one_mul]

lemma difference_loaded (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (j : E3 → ℝ) (w : Center A) :
    oneMark A g μ n j w.val = loaded A g μ n j w - loaded A g μ n j 0 := by
  unfold oneMark loaded
  apply congrArg (corner A g μ n j w.val 0 1 0 - ·)
  funext Z φ
  simp [corner]

lemma average_algebra {V : Type} [AddCommGroup V] [Module ℝ V] (a b : ℝ) (x y z : V) :
    (1/2:ℝ) • ((2*a) • x + (1-2*a) • z) + (1/2:ℝ) • ((2*b) • y + (1-2*b) • z) - z =
    a • (x-z) + b • (y-z) := by module

set_option maxHeartbeats 1200000 in
theorem sourced_linear (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (n : ℕ) (hj : Ward1.BC j)
    (u v : Center A) (a b : ℝ) :
    step A g μ n j (a • u + b • v).val =
      a • step A g μ n j u.val + b • step A g μ n j v.val := by
  let F := loaded A g μ n j
  have sm (x : Center A) (r : ℝ) : F (r • x) = r • F x + (1-r) • F 0 :=
    loaded_affine hc he n hj (by ring) (by simp)
  have av : F (a • u + b • v) = (1/2:ℝ) • F ((2*a) • u) + (1/2:ℝ) • F ((2*b) • v) :=
    loaded_affine hc he n hj (by norm_num) (by rw [smul_smul,smul_smul]; ring_nf)
  rw [sm,sm] at av
  have h : F (a • u + b • v) - F 0 = a • (F u - F 0) + b • (F v - F 0) := by
    exact (congrArg (· - F 0) av).trans (average_algebra a b _ _ _)
  funext Z φ
  simp only [step,difference_loaded,relabelRemainder,Pi.smul_apply,Pi.add_apply]
  split
  · exact congrFun (congrFun h _) _
  · simp

end
end ConformalPhi4.Limit
