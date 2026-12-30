import ConformalQFT.TwistedStack
import ConformalQFT.MeshShift
import ConformalQFT.MeshPairs

/-! Finite and infinite sums for the mesh source. Only the sampled values
of the source and of the translating field enter these identities. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC
open ConformalPhi4.BMS (scalingDimension)
open scoped SchwartzMap Real FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000

def line {N : ℕ} (H : ℕ) (Δ : ℝ) (f : R3 → ℝ) (x : Vector N) :=
  (H:ℝ)^(Δ-3) * ∑ i : Box N, x i * f (point H i.val)

def pairing (H : ℕ) (f : R3 → ℝ) (φ : Sm) :=
  (∑' z : Site, f (point H z) * DCutoff.eval φ (point H z)) / (H:ℝ)^3

def quadraticShift (F : ℝ → ℝ) (s : ℝ) (L k : ℕ) (f : R3 → ℝ) :=
  (∑' z, f (point (L^k) z) * shift F s L k f (point (L^k) z)) / ((L^k:ℕ):ℝ)^3

namespace Prefix
variable {a H L N : ℕ} {f : R3 → ℝ}

def weight (N H : ℕ) (Δ : ℝ) (f : R3 → ℝ) : Vector N :=
  (H:ℝ)^(Δ-3) • WithLp.toLp 2 (fun i : Box N => f (point H i.val))

lemma weight_inner (H : ℕ) (Δ : ℝ) (f : R3 → ℝ) (x : Vector N) :
    ⟪weight N H Δ f,x⟫ = line H Δ f x := by
  rw [weight,real_inner_smul_left,line]
  simp [PiLp.inner_apply,mul_comm]

lemma coord_small (hH : 0 < H) (hf : ∀ x, (a:ℝ)/4 ≤ ‖x‖ → f x = 0)
    {z : Site} (hz : f (point H z) ≠ 0) (i : Fin 3) :
    4 * |z i| < ((a*H:ℕ):ℤ) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  have h : ‖point H z‖ < (a:ℝ)/4 := lt_of_not_ge fun h => hz (hf _ h)
  rw [point,norm_smul_of_nonneg (by positivity),inv_mul_lt_iff₀ hp] at h
  have hi : |(z i:ℝ)| ≤ ‖embed z‖ := PiLp.norm_apply_le (embed z) i
  have ht : 4 * |(z i:ℝ)| < (a:ℝ)*H := by linarith
  exact_mod_cast ht

lemma sum_box (hH : 0 < H) (hf : ∀ x, (a:ℝ)/4 ≤ ‖x‖ → f x = 0) (g : Site → ℝ) :
    (∑' z, f (point H z) * g z) = ∑ i : Box (a*H), f (point H i.val) * g i.val := by
  rw [Finset.sum_coe_sort (Lattice.cube (a*H/2)) (fun z => f (point H z) * g z)]
  refine tsum_eq_sum fun z hz => ?_
  have he : f (point H z) = 0 := by
    by_contra hn
    refine hz (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_)
    have hi := coord_small hH hf hn i
    have := abs_le.mp (le_refl |z i|)
    omega
  rw [he,zero_mul]

lemma shift_box (F : ℝ → ℝ) (s : ℝ) (k : ℕ) (hH : 0 < L^k)
    (hf : ∀ x, (a:ℝ)/4 ≤ ‖x‖ → f x = 0) (i : Site) :
    shift F s L k f (point (L^k) i) =
      (∑ j : Box (a*L^k), prefixCov F s L k (i-j.val) * f (point (L^k) j.val)) /
        ((L^k:ℕ):ℝ)^3 := by
  rw [shift,← (Equiv.subLeft i).tsum_eq]
  simp only [Equiv.subLeft_apply,point_sub,sub_sub_cancel]
  simp_rw [mul_comm (prefixCov F s L k _) (f _)]
  rw [sum_box hH hf (fun j => prefixCov F s L k (i-j))]

lemma sample_eval (L k : ℕ) (ε : ℝ) (φ : Sm) (i : Box N) :
    sample N L k ε φ i =
      ((L^k:ℕ):ℝ)^(-scalingDimension ε) * DCutoff.eval φ (point (L^k) i.val) := by
  rw [Nat.cast_pow,← siteAt_eq]
  rfl

lemma sample_add (N L k : ℕ) (ε : ℝ) (φ ψ : Sm) :
    sample N L k ε (φ + ψ) = sample N L k ε φ + sample N L k ε ψ := by
  ext i
  rw [PiLp.add_apply,sample_eval,sample_eval,sample_eval,← mul_add]
  rfl

lemma scale_source {H : ℝ} (hH : 0 < H) (Δ : ℝ) :
    H^(Δ-3) * H^(-Δ) = (H^3)⁻¹ := by
  rw [← Real.rpow_add hH,show Δ-3 + -Δ = -((3:ℕ):ℝ) by push_cast; ring,
    Real.rpow_neg hH.le,Real.rpow_natCast]

lemma line_values (k : ℕ) (hH : 0 < L^k) (ε : ℝ)
    (hf : ∀ x, (a:ℝ)/4 ≤ ‖x‖ → f x = 0) (φ : Sm) (g : Site → ℝ)
    (hp : ∀ i : Box (a*L^k), DCutoff.eval φ (point (L^k) i.val) = g i.val) :
    line (L^k) (scalingDimension ε) f (sample (a*L^k) L k ε φ) =
      (∑' z, f (point (L^k) z) * g z) / ((L^k:ℕ):ℝ)^3 := by
  rw [line,sum_box hH hf g,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sample_eval,hp,← mul_assoc,← mul_assoc,scale_source (by exact_mod_cast hH)]
  ring

end Prefix

lemma sample_line {a L : ℕ} (ha : Odd a) (ho : Odd L) (k : ℕ) (ε : ℝ) (f : R3 → ℝ)
    (hf : ∀ x, (a:ℝ)/4 ≤ ‖x‖ → f x = 0) (φ : Sm) :
    line (L^k) (scalingDimension ε) f (sample (a*L^k) L k ε φ) = pairing (L^k) f φ := by
  have hH : 0 < L^k := pos_of_mul_pos_right (ha.mul (ho.pow (n := k))).pos (Nat.zero_le a)
  exact Prefix.line_values k hH ε hf φ (fun z => DCutoff.eval φ (point (L^k) z)) fun _ => rfl

end
end ConformalQFT.Lattice.Mesh
