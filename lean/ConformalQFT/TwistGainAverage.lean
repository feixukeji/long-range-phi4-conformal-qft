import ConformalQFT.TwistGainBasic

/-! Integrate the marked activity on the fine lattice first. Splitting
the regulator between background and noise makes a single integrable
majorant available on each bounded interval of a direction line. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (reg along)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500

def avg (γ : Measure Sm) (u : Sm → ℂ) (φ : Sm) := ∫ ζ, u (φ+ζ) ∂γ

variable {a : ℕ} {κ h b : ℝ} {γ : Measure Sm} {X : Finset (Volume.Site a)}

lemma average (hk : 0 < κ) (ht : ∀ᵐ ζ ∂γ, twistedField a ζ)
    (hi : Integrable (reg (4*κ) X) γ) (hc : (∫ ζ, reg (4*κ) X ζ ∂γ) ≤ 2^X.card)
    {u : Sm → ℂ} (hm : ∀ ψ : Sm, Measurable (fun ζ => u (ψ+ζ)))
    (hb : 0 ≤ b) (hu : NineBound h (2*κ) X u b) :
    NineBound h (4*κ) X (avg γ u) (b * 2^X.card) := by
  intro φ hp f hf
  have hf' : Dir h X f := hf
  let S := {ζ | twistedField a ζ}
  let g (ζ : Sm) (t : ℝ) := S.indicator (fun z => u (φ+t • f+z)) ζ
  have h₁ (t) : Measurable fun ζ => g ζ t := (hm _).indicator (twisted_measurable _)
  have he (ζ) (hz : ζ ∈ S) : g ζ = along u (φ+ζ) f := by
    funext t
    rw [show g ζ t = u (φ+t • f+ζ) from Set.indicator_of_mem hz _,add_right_comm]
    rfl
  have h₂ (ζ) : ContDiff ℝ 9 (g ζ) := by
    by_cases hz : ζ ∈ S
    · rw [he ζ hz]
      exact (hu _ (add_twisted hp hz) f hf).1
    simp only [g,Set.indicator_of_notMem hz]
    exact contDiff_const
  have h₃ (ζ t) : Jn 9 (g ζ) t ≤ b * reg (4*κ) X (φ+t • f) * reg (4*κ) X ζ := by
    by_cases hz : ζ ∈ S
    · rw [he ζ hz]
      have hj := hu.time (add_twisted hp hz) hf' t
      rw [add_right_comm φ ζ] at hj
      have hA := Volume.reg_add (by positivity : 0 ≤ 2*κ) X (φ+t • f) ζ
      rw [show 2*(2*κ) = 4*κ by ring] at hA
      rw [mul_assoc]
      exact hj.trans (mul_le_mul_of_nonneg_left hA hb)
    simp only [g,Set.indicator_of_notMem hz,Jn_const,norm_zero]
    exact mul_nonneg (mul_nonneg hb (Volume.reg_pos ..).le) (Volume.reg_pos ..).le
  have hdom (s : ℝ) : ∃ D : Sm → ℝ, Integrable D γ ∧
      ∀ ζ, ∀ t ∈ Metric.ball s 1, Jn 9 (g ζ) t ≤ D ζ := by
    obtain ⟨C,hC⟩ := reg_line (by positivity : 0 ≤ 4*κ) X φ f s
    exact ⟨_,hi.const_mul (b*C),fun ζ t h => (h₃ ζ t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC t h) hb) (Volume.reg_pos ..).le)⟩
  have hall : along (avg γ u) φ f = fun t => ∫ ζ, g ζ t ∂γ := by
    funext t
    exact integral_congr_ae (ht.mono fun ζ hz => (Set.indicator_of_mem (show ζ ∈ S from hz)
      (fun z => u (φ+t • f+z))).symm)
  rw [hall]
  refine ⟨(iter_integral h₁ h₂ hdom).1,(Jn_integral_le h₁ h₂ hdom 0
    (hi.const_mul (b*reg (4*κ) X φ)) (fun ζ => by simpa using h₃ ζ 0)).trans ?_⟩
  rw [integral_const_mul,mul_right_comm b]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb) (Volume.reg_pos ..).le

variable {L : ℕ} [NeZero a] [NeZero L] {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (ha : Odd a) (ho : Odd L)
    (hl : 43 ≤ L) (hsize : 3 ≤ a)

include he hl hsize in
theorem avg_box (k : ℕ) (hk : κ ∈ Set.Ioc 0
    ((mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose / 108))
    {W : Volume.Activities (a*L)} (hm : Volume.Local W) {Y : Finset (Volume.Site (a*L))}
    (hb : 0 ≤ b) (hu : NineBound h (2*κ) Y (W Y) b) :
    NineBound h (4*κ) Y (avg (boxNoise hs F (power ε) ha ho k) (W Y)) (b * 2^Y.card) := by
  have hp := hk.1
  have ht : ∀ᵐ ζ ∂boxNoise hs F (power ε) ha ho k, twistedField (↑(a*L):ℝ) ζ := by
    rw [Nat.cast_mul]
    exact box_twisted ha ho hs F (power ε) k
  have h₁ := box_regulator hs hr hB hF hn he ha ho hl hsize k
    (κ := 4*κ) ⟨by positivity,by
      rw [← mul_assoc,show (27:ℝ)*4 = 108 by norm_num,mul_comm]
      exact (le_div_iff₀ (by norm_num : (0:ℝ) < 108)).mp hk.2⟩ (κ' := 4*κ)
    ⟨by positivity,le_rfl⟩ .large 0 Y
  simp only [Volume.Mode.reg,Volume.Mode.cost,add_zero] at h₁
  have heq : (fun ζ => ∏ i ∈ Y, Volume.G 6 (4*κ) ζ (Volume.lower L Volume.rep i)) =ᵐ[
      boxNoise hs F (power ε) ha ho k] reg (4*κ) Y := by
    filter_upwards [ht] with ζ hz
    exact Finset.prod_congr rfl fun i _ =>
      G_twisted hz (Volume.residue_lower Volume.reduce_rep i) _
  refine average hp ht (h₁.1.congr heq) ?_ ?_ hb hu
  · rw [← integral_congr_ae heq]
    exact h₁.2.trans_eq (by simp [Volume.G,qI])
  intro ψ
  exact hm.eval (u := fun ζ => ψ+ζ) (fun x _ =>
    measurable_const.add (Volume.eval_meas x))

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
