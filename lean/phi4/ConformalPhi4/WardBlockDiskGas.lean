import ConformalPhi4.WardBlockDisk

/-! A scalar holomorphic extension of a whole finite gas. The
majorant may depend on the period, but is integrable in the shell. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) diskGasEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (he : P.A*ε ≤ 1) (hx : ‖x‖ ≤ 1/10)
    (hz : ‖z‖ ≤ 2) (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable (room : Room A)

omit [NeZero P.L] in
lemma NormBound.entry {v : Activities a} {b : ℝ} (hv : NormBound A P.κ v b)
    (hφ : φ ∈ periodicSet a) (Y : Finset (Site a)) (hY : Y.Nonempty) :
    ‖v Y φ‖ ≤ b * reg P.κ Y φ := by
  obtain ⟨i,hi⟩ := hY
  obtain ⟨_,_,k,_,hk,h⟩ := hv
  have ht := hk.weaken zero_le_one (one_le_pow₀ P.L1.le)
  have hu := (single_le_sum (f := fun X => (1:ℝ)^X.card * k X)
    (fun _ _ => mul_nonneg (by positivity) (hk.nonneg _))
    (show Y ∈ univ.powerset.filter (fun X => i ∈ X) from
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hi⟩)).trans (ht.bound i)
  rw [one_pow,one_mul] at hu
  have h₁ := (h Y).mono hu
  exact (show ‖v Y φ‖ ≤ Jn 9 (along (v Y) φ 0) 0 by
    simpa only [along,zero_smul,add_zero] using norm_le_Jn 9 (along (v Y) φ 0) 0).trans
      (h₁ φ hφ 0 (Direction.zero (h_pos A).le Y)).2

def patchCost (_A : D.Dynamics P ε) :=
  1/54 + (lineCost P (D.center P.L ε) + lineCost P (D.center P.L ε))

include ha hc room hx hz in
lemma disk_full (k : ℕ) :
    NormBound A P.κ (diskPatch A g m k x z a) (patchCost A) := by
  have h₁ := disk_chart hc room.small hx hz ha k
  have h₂ := state_chart_bound (A := A) (hc.adm k) ha room.small (hc.finite k)
  have h₃ := h₁.minus h₂
  have hh : chartField a (a/3) A (diskData A g m k x z - A.bulkInput g m k) =
      chartField a (a/3) A (diskData A g m k x z) -
        chartField a (a/3) A (stateK A (A.path g m k)) := by
    funext Y ζ
    simp only [chartField,Pi.sub_apply]
    split
    · rfl
    simp
  obtain ⟨hjet,hr⟩ := torusK_uniform room hc k ha
  have hl : 1 ≤ (P.L:ℝ)^5 := one_le_pow₀ P.L1.le
  have hu := hr.weaken (zero_le_one.trans hl)
    ((le_mul_of_one_le_left (zero_le_one.trans hl) one_le_two).trans room.weight)
  have hb := seed_norm (A := A) (torusK_local A g m k) (torusK_supported A g m k)
    hu (fun X => (hjet X).1)
  rw [diskPatch,hh]; exact hb.plus h₃

def diskGas (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (φ : Sm) (z : ℂ) :=
  Z (torusCells A g m k x φ a z) (atField (diskPatch A g m k x z a) φ)

def gasBound (a : ℕ) [NeZero a] (A : D.Dynamics P ε) :=
  ∑ S ∈ fams Adj (univ : Finset (Site a)), (2:ℝ)^(univ \ U S).card * patchCost A ^ S.card

include ha hc room hx hz hφ in
lemma disk_gas_bound (k : ℕ) :
    ‖diskGas a A g m k x φ z‖ ≤ gasBound a A * reg P.κ (univ : Finset (Site a)) φ := by
  have hb := disk_full hc hx hz ha room k
  rw [diskGas,Z,gasOn,gasBound,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun S hS => ?_)
  have hpos := lineCost_nn A
  have hn : 0 ≤ patchCost A := by unfold patchCost; positivity
  rw [norm_mul,norm_prod,norm_prod,mul_assoc]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · rw [← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => disk_cell hc room.small hx hz k φ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (reg_mono P.κp.le (subset_univ (U S)) φ) (pow_nonneg hn _))
  rw [reg_U (mem_fams.mp hS).2.2,← prod_const,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun Y hY => hb.entry hφ Y ((mem_fams.mp hS).2.1 Y hY))

omit [NeZero a] [NeZero P.L] in
lemma varied_entire (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (φ : Sm) (x : A.Tangent)
    (Y : Finset Blk) : Differentiable ℂ (fun z => variedActivity A g m k φ x z Y) := by
  let u := A.input g m k
  let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ Y φ
  have h (z : ℂ) : variedActivity A g m k φ x z Y =
      ((u.g+z*dotG A x)^2 * localQ P.L 0 1 (A.J.D.C:E3 → ℝ) u.w ψ) *
        Complex.exp (-((u.g+z*dotG A x)*potential Set.univ 1 0 (Frame.variance₀ A) ψ +
          (u.m+z*dotM A x)*potential Set.univ 0 1 (Frame.variance₀ A) ψ)) +
        (u.R Y ψ + z * (dotR A x).val Y ψ) := by
    rw [variedActivity,qFactor,q_scale,cellFactor,potential_decompose]; rfl
  simp_rw [h]
  fun_prop

lemma disk_entire (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ)
    (x : A.Tangent) (φ : Sm) : Differentiable ℂ (diskGas a A g m k x φ) := by
  have hcell (i : Site a) : Differentiable ℂ (fun z => torusCells A g m k x φ a z i) := by
    have ht := A.trace_bound (X := {sectionCell i}) (i := 0) (by simp [sectionCell,block])
    exact (cell_change ht _ _ (dotG A x) (dotM A x) _).entire.value _
  have hK (Y : Finset (Site a)) :
      Differentiable ℂ (fun z => diskPatch A g m k x z a Y φ) := by
    simp only [diskPatch,Pi.add_apply,chartField]
    split
    · simp only [evalData,Pi.sub_apply]
      change Differentiable ℂ (fun z => _ + (evalData A (diskData A g m k x z) _ φ - _))
      simp_rw [disk_data_eq]
      exact ((varied_entire A g m k φ x _).sub_const _).const_add _
    exact differentiable_const _
  unfold diskGas Z gasOn
  exact Differentiable.fun_sum fun S _ =>
    (Differentiable.fun_finsetProd fun i _ => hcell i).mul
      (Differentiable.fun_finsetProd fun Y _ => hK Y)

end
end ConformalPhi4.Volume
