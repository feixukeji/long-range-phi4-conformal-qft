import ConformalQFT.BridgeLawDifference

/-! When the stationary Gram function is smooth, secants in the
Hilbert space are Cauchy. Their limits again have smooth stationary
Gram functions, so the argument can be iterated. -/
namespace ConformalQFT.Lattice.Bridge
open Filter Topology Set ConformalPhi4 Flow Flow.FC Classical
open scoped InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
set_option Elab.async false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : E3 → ℝ} {k : E3 → H}

lemma feature_continuous (h : Continuous F) (hk : ∀ x y, ⟪k x,k y⟫_ℝ = F (x-y)) :
    Continuous k := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have ht := (h.tendsto 0).comp (show Tendsto (fun y : E3 => y-x) (𝓝 x) (𝓝 0) by
    simpa using (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub_const x)
  have hu := (((ht.const_mul 2).const_sub (F 0)).add_const (F 0)).sqrt
  rw [show F 0 - 2*F 0 + F 0 = 0 by ring,Real.sqrt_zero] at hu
  refine hu.congr fun y => ?_
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (k y - k x)),norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hk,hk,hk,sub_self,sub_self]
  rfl

def secant (k : E3 → H) (x v : E3) (t : ℝ) := t⁻¹ • (k (x+t • v) - k x)

lemma secant_inner (hk : ∀ x y, ⟪k x,k y⟫_ℝ = F (x-y)) (x v : E3) (t s : ℝ) :
    ⟪secant k x v t,secant k x v s⟫_ℝ = mixed F v t s := by
  simp only [secant,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,hk,
    add_sub_add_left_eq_sub,add_sub_cancel_left,sub_self,show x-(x+s • v) = 0-s • v by abel,mixed]
  ring

lemma secant_cauchy (h : ContDiff ℝ ∞ F) (hk : ∀ x y, ⟪k x,k y⟫_ℝ = F (x-y)) (x v : E3) :
    Cauchy (map (secant k x v) (𝓝[≠] (0:ℝ))) := by
  let l := 𝓝[≠] (0:ℝ)
  let q := secant k x v
  let b := first (first F v) (-v) 0
  have hm : Tendsto (fun p : ℝ × ℝ => ⟪q p.1,q p.2⟫_ℝ) (l ×ˢ l) (𝓝 b) := by
    simp only [q,secant_inner hk]
    exact mixed_limit h v
  have ht : Tendsto (fun t => ‖q t‖^2) l (𝓝 b) := by
    simpa only [Function.comp_def,Function.diag,real_inner_self_eq_norm_sq] using hm.comp tendsto_diag
  have hs := (((ht.comp (tendsto_fst (g := l))).sub (hm.const_mul 2)).add
    (ht.comp tendsto_snd)).sqrt
  rw [show b - 2*b + b = 0 by ring,Real.sqrt_zero] at hs
  refine (IsUniformAddGroup.cauchy_map_iff_tendsto ..).mpr
    ⟨inferInstance,tendsto_zero_iff_norm_tendsto_zero.mpr (hs.congr fun p => ?_)⟩
  exact (congrArg Real.sqrt (norm_sub_sq_real (q p.1) (q p.2)).symm).trans
    (Real.sqrt_sq (norm_nonneg _))

def velocity (k : E3 → H) (x v : E3) := deriv (fun t : ℝ => k (x+t • v)) 0

variable [CompleteSpace H] (h : ContDiff ℝ ∞ F) (hk : ∀ x y, ⟪k x,k y⟫_ℝ = F (x-y))
include h hk

lemma velocity_deriv (x v : E3) :
    HasDerivAt (fun t : ℝ => k (x+t • v)) (velocity k x v) 0 := by
  obtain ⟨u,hu⟩ := cauchy_map_iff_exists_tendsto.mp (secant_cauchy h hk x v)
  have hd : HasDerivAt (fun t : ℝ => k (x+t • v)) u 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add,zero_smul,add_zero]
    exact hu
  rw [velocity,hd.deriv]
  exact hd

lemma velocity_inner (x y v : E3) :
    ⟪velocity k x v,k y⟫_ℝ = first F v (x-y) := by
  have hd := (velocity_deriv h hk x v).inner ℝ (hasDerivAt_const (0:ℝ) (k y))
  simp only [hk,inner_zero_right,zero_add] at hd
  have hp : HasDerivAt (fun t : ℝ => x+t • v - y) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x).sub_const y
  have he := ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hp)
  simp only [Function.comp_def,zero_smul,add_zero] at he
  exact hd.unique he

lemma velocity_pair (x y v w : E3) :
    ⟪velocity k x v,velocity k y w⟫_ℝ = first (first F v) (-w) (x-y) := by
  have hd := (hasDerivAt_const (0:ℝ) (velocity k x v)).inner ℝ (velocity_deriv h hk y w)
  simp only [velocity_inner h hk,inner_zero_left,add_zero] at hd
  have hp : HasDerivAt (fun t : ℝ => x - (y+t • w)) (-w) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add y).const_sub x
  have he := (((first_smooth h v).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hp)
  simp only [Function.comp_def,zero_smul,add_zero] at he
  exact hd.unique he

end
end ConformalQFT.Lattice.Bridge
