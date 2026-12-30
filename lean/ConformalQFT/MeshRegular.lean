import ConformalQFT.MeshStep
import ConformalPhi4.BMS.Regularity

/-! Finite-order activity regularity for mesh potentials, extraction
polynomials and the interpolated single-block factor. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.StepReg
open private point_shrink from ConformalQFT.MeshShrink

variable {M L σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {l : Blk}

/-- Evaluation of any of the low-order traces is linear and controlled
by the direction seminorm, including on the boundary of the block. -/
private lemma trace_reg (n : ℕ) (hs : 4 ≤ σ) (x : X) (a : {a // a ∈ mi 2})
    {y : E3} (hy : y ∈ Flow.FC.cube x.val.pos) :
    Reg n (fun φ : BMS.Field σ hσ X => (fieldTrace φ x a y : ℂ)) := by
  let F : BMS.Field σ hσ X →ₗ[ℝ] ℝ := {
    toFun φ := fieldTrace φ x a y
    map_add' φ ψ := trace_sum φ ψ x a hy
    map_smul' c φ := trace_scale c φ x a hy }
  have hT : TraceBound σ hσ X := trace_bound_uniform hs
  refine QEstimate.activity_of_jets n hT _ ?_
  obtain ⟨C, _, hC⟩ := hT
  let T := Complex.ofRealCLM.comp (F.mkContinuous C fun φ =>
    (trace_le_direction φ x a hy).trans (hC φ))
  have ht (φ : BMS.Field σ hσ X) : ‖T φ‖ ≤ directionNorm σ hσ X φ := by
    change ‖(fieldTrace φ x a y : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact trace_le_direction φ x a hy
  exact fun R _ => ⟨R, fun φ hφ => QEstimate.Jets.linear T ((ht φ).trans hφ)
    (fun v hv => (ht v).trans hv)⟩

private lemma reg_pow {n : ℕ} {f : BMS.Field σ hσ X → ℂ} (hf : Reg n f) (k : ℕ) :
    Reg n (fun φ => f φ ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact Reg.const _
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

private lemma reg_div_const {n : ℕ} {f : BMS.Field σ hσ X → ℂ} (hf : Reg n f) (c : ℂ) :
    Reg n (fun φ => f φ / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (Reg.const c⁻¹)

private lemma onsite_reg {n : ℕ} {f : BMS.Field σ hσ X → ℝ}
    (hf : Reg n (fun φ => (f φ : ℂ))) (g m : ℂ) (b : ℝ) :
    Reg n (fun φ => onsite g m b (f φ)) := by
  simp only [onsite, wick4, wick2, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  have h₂ := reg_pow hf 2
  have h₄ := ((reg_pow hf 4).sub ((Reg.const (6*(b:ℂ))).mul h₂)).add (Reg.const (3*(b:ℂ)^2))
  exact ((Reg.const g).mul h₄).add ((Reg.const m).mul (h₂.sub (Reg.const (b:ℂ))))

theorem potential_reg (n : ℕ) (hM : Odd M) (hs : 4 ≤ σ) (Y : Finset Site) (g m : ℂ) (b : ℝ) :
    Reg n (meshPotential (hσ := hσ) (X := X) M Y g m b) := by
  unfold meshPotential
  refine Reg.sum _ fun x _ => reg_div_const (Reg.sum _ fun z hz => onsite_reg ?_ g m b) _
  exact trace_reg n hs x (zeroIndex 2) (cb_sub_cube (point_in_cb hM x.val (Finset.mem_sdiff.mp hz).1))

theorem extractQ_reg (n : ℕ) (hM : Odd M) (hs : 4 ≤ σ) (v : ℕ → Site → ℝ) (g : ℂ)
    (c : ℝ) (W : Finset Blk) :
    Reg n (meshExtractQ (hσ := hσ) (l := l) M v g c W) := by
  unfold meshExtractQ
  refine Reg.add (reg_div_const (Reg.sum _ fun z hz => onsite_reg ?_ _ _ c) _) (Reg.const _)
  exact trace_reg (X := {l}) n hs ⟨l, Finset.mem_singleton_self _⟩ (zeroIndex 2)
    (cb_sub_cube (point_in_cb hM l hz))

theorem extractR_reg (n : ℕ) (hM : Odd M) (ho : Odd L) (hs : 4 ≤ σ) (d : ℝ)
    (W : Finset Blk) (a : Coefficients) :
    Reg n (meshExtractR (hσ := hσ) (l := l) M L d W a) := by
  unfold meshExtractR
  refine Reg.sum _ fun Y _ => Reg.sum _ fun x hx => reg_div_const (Reg.sum _ fun z hz => ?_) _
  have hy : (point (M*L) z).ofLp ∈ Flow.FC.cube l.pos := by
    rw [point_shrink, ← (Finset.mem_filter.mp hx).2]
    exact cb_sub_cube (shrink_cb ho x ⟨_, point_in_cb hM x hz, rfl⟩)
  have ht (i : {i // i ∈ mi 2}) := trace_reg (hσ := hσ) (X := {l}) n hs
    ⟨l, Finset.mem_singleton_self _⟩ i hy
  have hu := (Reg.const (↑((L:ℝ)^(-d):ℝ) : ℂ)).mul (ht (zeroIndex 2))
  have hp (j : Fin 3) := (Reg.const (↑((L:ℝ)^(-d-1):ℝ) : ℂ)).mul (ht (Spatial.first j))
  simp only [extractionValue, extractionPolynomial, Complex.ofReal_mul]
  have h₄ := (Reg.const (a Y 0)).mul (reg_pow hu 4)
  have h₂ := (Reg.const (a Y 1)).mul (reg_pow hu 2)
  refine ((h₄.add h₂).add (Reg.sum _ fun j _ => ?_)).add (Reg.const (a Y 5))
  exact ((Reg.const (a Y (j.castAdd 3 + 2))).mul hu).mul (hp j)

theorem single_reg (n : ℕ) (hM : Odd M) (hs : 4 ≤ σ) (g m : ℂ) (b b' : ℝ) (z : ℂ)
    (ζ : BMS.Field σ hσ {l}) : Reg n (Mesh.single M g m b b' z ζ) := by
  have hv (g m : ℂ) (c : ℝ) := Mesh.potential_reg (hσ := hσ) (X := {l}) n hM hs ∅ g m c
  have diff (g m : ℂ) := ((hv g m b).shift ζ).sub (hv g m b')
  have he := (hv g m b').neg.exp
  have ha := he.mul (diff g 0).neg
  have hb := he.mul ((reg_div_const (reg_pow (diff g 0) 2) 2).sub (diff 0 m))
  have hp := ((hv g m b).neg.exp.shift ζ).sub he
  exact (((Reg.const z).mul ha).add ((Reg.const (z^2)).mul hb)).add
    ((Reg.const (z^3)).mul ((hp.sub ha).sub hb))

end ConformalQFT.Lattice.Mesh
