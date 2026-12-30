import ConformalQFT.MeshDomain

/-! Complex affine lines in the mesh interaction coordinates. The
origin of a line need not be in the domain of the transformation. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
noncomputable section

variable {σ : ℕ} {hσ : 2 ≤ σ}

def Input.line (u v : Input σ hσ) (z : ℂ) : Input σ hσ where
  g := u.g + z * v.g
  m := u.m + z * v.m
  w := u.w + z • v.w
  R := fun X φ => u.R X φ + z * v.R X φ

def Input.diff (u v : Input σ hσ) : Input σ hσ where
  g := u.g-v.g
  m := u.m-v.m
  w := u.w-v.w
  R := fun X φ => u.R X φ - v.R X φ

@[simp] theorem Input.line_zero (u v : Input σ hσ) : u.line v 0 = u := by
  simp [Input.line]

@[simp] theorem Input.line_diff (u v : Input σ hσ) : u.line (v.diff u) 1 = v := by
  simp [Input.line,Input.diff]

lemma potential_diff {g m : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (hm : DifferentiableAt ℂ m z) (H : ℕ) (Y : Finset Site) (c : ℝ) {X : Finset Blk}
    (φ : BMS.Field σ hσ X) :
    DifferentiableAt ℂ (fun y => meshPotential H Y (g y) (m y) c φ) z := by
  unfold meshPotential onsite
  fun_prop

lemma q_diff {g : ℂ → ℂ} {w : ℂ → Kernels} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (hw : ∀ p r, DifferentiableAt ℂ (fun y => w y p r) z)
    (H L i : ℕ) (C : Site → ℝ) {X : Finset Blk} (φ : BMS.Field σ hσ X) :
    DifferentiableAt ℂ (fun y => meshQ H L i (g y) C (w y) φ) z := by
  by_cases hx : IsPoly L i X
  · simp only [meshQ,if_pos hx,pairValue,wickPair]
    fun_prop
  · simp only [meshQ,if_neg hx]
    exact differentiableAt_const _

lemma activity_entire (H L i : ℕ) (C : Site → ℝ) (u v : Input σ hσ)
    (X : Finset Blk) (φ : BMS.Field σ hσ X) :
    Differentiable ℂ (fun z => (u.line v z).activity H L i C X φ) := by
  intro z
  have hg : DifferentiableAt ℂ (fun y => (u.line v y).g) z := by simp only [Input.line]; fun_prop
  have hm : DifferentiableAt ℂ (fun y => (u.line v y).m) z := by simp only [Input.line]; fun_prop
  have hw (p r) : DifferentiableAt ℂ (fun y => (u.line v y).w p r) z := by
    simp only [Input.line,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    fun_prop
  exact ((q_diff (w := fun y => (u.line v y).w) hg hw H L i C φ).mul
    (potential_diff hg hm H ∅ (C 0) φ).neg.cexp).add
      (show DifferentiableAt ℂ (fun y => u.R X φ + y*v.R X φ) z by fun_prop)

end
end ConformalQFT.Lattice.Mesh
