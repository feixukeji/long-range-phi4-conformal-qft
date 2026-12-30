import ConformalQFT.RadialGapTrack

/-! A bound on the connected response uniform in the observation scale,
the remaining depth and the test in a bounded family. The input mark is
real, with no parity restriction. -/

namespace ConformalQFT.Radial.Mark
open MeasureTheory Set Filter Topology ConformalPhi4
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics Dynamics.Frame FSp
open Dynamics.Initial Frame.MobileSource
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l r : ℕ} {odd : Bool} {a R M T : ℝ}
    {f : ConformalQFT.Test}
local notation "r₀" => Abstract.rate P.L (scalingDimension ε)

def sourcePrice (D : DCutoff) (U : PairPlan P) (C R M T : ℝ) (r : ℕ) :=
  max (mobileTotal D U C M T r) (floorPrice D R M)

def charge (D : DCutoff) (U : PairPlan P) (C e R M T : ℝ) (r : ℕ) :=
  let K := sourcePrice D U C R M T r
  let r' := Abstract.rate P.L (scalingDimension e)
  let W := Abstract.PairRun.fee K (Abstract.shell P.L (scalingDimension e)) r'
  |K * (W+W)| * (trackPrice P C * (1-r')⁻¹)

lemma charge_nn (d : Limit.PointCase F U ν) (R M T : ℝ) (r : ℕ) :
    0 ≤ charge D U C ε R M T r := by
  have ht := trackPrice_pos P d.ctx.cp
  have hp := sub_pos.mpr (rate_lt A)
  exact mul_nonneg (abs_nonneg _) (mul_nonneg ht.le (inv_nonneg.mpr hp.le))

lemma den_bound (d : Limit.PointCase F U ν) (hf : BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (n l : ℕ) :
    1 ≤ floorPrice D R M * |den A g m n l r 0 f| := by
  have he : recenter f hf.compact 0 = f := by ext x; rw [recenter_apply, add_zero]
  simpa only [neg_zero, he] using d.floor hf hr n l 0

lemma den_ne (d : Limit.PointCase F U ν) (hf : BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (n l : ℕ) : den A g m n l r 0 f ≠ 0 := by
  have hd := den_bound d hf hr n l
  intro h
  rw [h, abs_zero, mul_zero] at hd
  exact one_ne_zero (le_antisymm hd zero_le_one)

theorem read_parity (d : Limit.PointCase F U ν) (hf : BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (ht : Volume.mass (f ∘ euclid) ≤ T)
    (n l : ℕ) (v : A.RealV) (hv : Parity A (PairPlan.sign odd) v.val.val) (ha : Spare v.val a) :
    |reading A g m n l r 0 f v| ≤ charge D U C ε R M T r * a := by
  let K := sourcePrice D U C R M T r
  have hT : 0 ≤ T := le_trans (integral_nonneg fun _ => abs_nonneg _) ht
  have hS : MobileSetup F U R M T K r 0 f :=
    d.ctx.mobile_setup d.mobile d.region hf hr hT ht (le_max_left ..)
  obtain ⟨V⟩ := hS.trajectory n
  have hd := (den_bound d hf hr n l).trans
    (mul_le_mul_of_nonneg_right (show floorPrice D R M ≤ K from le_max_right ..) (abs_nonneg _))
  have hq := track_fits d.ctx n v hv ha
  have hcon := MobileSource.contactRun hS V (track F n v hv) hq l hd
  have ht' := trackPrice_pos P d.ctx.cp
  have h₀ := mul_nonneg ht'.le ha.1
  have he := hcon.estimate hS.budget V.source V.start (fun _ => h₀)
  have hp : 0 < r₀ := Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _
  have hu := rate_lt A
  have hρ : Abstract.responseRate odd r₀ ≤ r₀ := by
    unfold Abstract.responseRate
    split
    · exact le_rfl
    · exact mul_le_of_le_one_left hp.le hu.le
  have hρ' : 0 ≤ Abstract.responseRate odd r₀ := by
    unfold Abstract.responseRate
    split <;> positivity
  have hsum : (∑ i ∈ Finset.range (l+1), Abstract.responseRate odd r₀ ^ i) ≤ (1-r₀)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hp.le hu]
    exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hρ' hρ i).trans
      ((summable_geometric_of_lt_one hp.le hu).sum_le_tsum _ (fun _ _ => by positivity))
  simp only [norm_zero, Abstract.reach, zero_div, neg_zero, Real.rpow_zero, mul_one,
    ← Finset.mul_sum] at he
  refine he.trans ?_
  unfold charge
  dsimp only
  refine (mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left hsum h₀)
    (mul_nonneg h₀ (Finset.sum_nonneg fun _ _ => pow_nonneg hρ' _)) (abs_nonneg _)).trans_eq ?_
  unfold K
  ring

theorem read_bound (d : Limit.PointCase F U ν) (hf : BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (ht : Volume.mass (f ∘ euclid) ≤ T) (n l : ℕ)
    (v : A.RealV) (ha : Spare v.val a) :
    |reading A g m n l r 0 f v| ≤ 3 * charge D U C ε R M T r * a := by
  have h₁ := read_parity (odd := false) d hf hr ht n l (A.realEven v)
    (NoiseMap.parity_even v.val) ha.even
  have h₂ := read_parity (odd := true) d hf hr ht n l (v - A.realEven v)
    (NoiseMap.parity_odd v.val) (ha.sub ha.even)
  have he := d.lin hf.compact ((show TestAt 0 R M f from hf).encloses hr)
    n l (v - A.realEven v) (A.realEven v) 1
  rw [one_smul, sub_add_cancel v (A.realEven v), one_mul] at he
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add h₂ h₁).trans_eq (by ring))

end
end ConformalQFT.Radial.Mark
