import ConformalQFT.BridgeMark
import ConformalQFT.TwistGain

/-! The marked average on the periodic fine torus. At zero background
the joint regulator contains two copies of the noise gradient energy. -/
namespace ConformalQFT.Lattice.Bridge.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical JetN
open Volume (reg along JetBd Direction Mode lower rep)
open DCutoff (periodicSet)
open Mesh.Quotient.Gain (avg)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false

variable {a : ℕ} {κ h b : ℝ} {γ : Measure Sm} {X : Finset (Volume.Site a)}

lemma average (hk : 0 < κ) (ht : ∀ᵐ ζ ∂γ, ζ ∈ periodicSet a)
    (hi : Integrable (reg (4*κ) X) γ) (hc : (∫ ζ, reg (4*κ) X ζ ∂γ) ≤ 2^X.card)
    {u : Sm → ℂ} (hm : ∀ ψ : Sm, Measurable (fun ζ => u (ψ+ζ)))
    (hb : 0 ≤ b) (hu : JetBd h (2*κ) X u b) :
    JetBd h (4*κ) X (avg γ u) (b * 2^X.card) := by
  intro φ hp f hf
  let S := periodicSet a
  let g (ζ : Sm) (t : ℝ) := S.indicator (fun z => u (φ+t • f+z)) ζ
  have h₁ (t) : Measurable fun ζ => g ζ t :=
    (hm _).indicator (DCutoff.measurable_periodicSet _)
  have he (ζ) (hz : ζ ∈ S) : g ζ = along u (φ+ζ) f := by
    funext t
    rw [show g ζ t = u (φ+t • f+ζ) from Set.indicator_of_mem hz _,add_right_comm]
    rfl
  have hper (ζ) (hz : ζ ∈ S) : φ + ζ ∈ periodicSet a :=
    fun x z => congrArg₂ (· + ·) (hp x z) (hz x z)
  have h₂ (ζ) : ContDiff ℝ 9 (g ζ) := by
    by_cases hz : ζ ∈ S
    · rw [he ζ hz]
      exact (hu _ (hper ζ hz) f hf).1
    simp only [g,Set.indicator_of_notMem hz]
    exact contDiff_const
  have h₃ (ζ t) : Jn 9 (g ζ) t ≤ b * reg (4*κ) X (φ+t • f) * reg (4*κ) X ζ := by
    by_cases hz : ζ ∈ S
    · rw [he ζ hz]
      have hj := hu.at_time (hper ζ hz) hf t
      rw [add_right_comm φ ζ] at hj
      have hA := Volume.reg_add (by positivity : 0 ≤ 2*κ) X (φ+t • f) ζ
      rw [show 2*(2*κ) = 4*κ by ring] at hA
      rw [mul_assoc]
      exact hj.trans (mul_le_mul_of_nonneg_left hA hb)
    simp only [g,Set.indicator_of_notMem hz,Jn_const,norm_zero]
    exact mul_nonneg (mul_nonneg hb (Volume.reg_pos ..).le) (Volume.reg_pos ..).le
  have hdom (s : ℝ) : ∃ D : Sm → ℝ, Integrable D γ ∧
      ∀ ζ, ∀ t ∈ Metric.ball s 1, Jn 9 (g ζ) t ≤ D ζ := by
    obtain ⟨C,hC⟩ := Mesh.Quotient.Gain.reg_line (by positivity : 0 ≤ 4*κ) X φ f s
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

lemma joint_zero (hk : 0 < κ) {α : ℝ} (ha : 0 ≤ α) (ζ : Sm) (l : Blk) :
    Volume.G 6 (4*κ) ζ l ≤ Mode.joint.reg 6 (3*κ) α 0 ζ l := by
  refine (Volume.G_le (by linarith : 4*κ ≤ 6*κ) ζ l).trans ?_
  have he : Volume.G 6 (6*κ) ζ l = Volume.G 6 (3*κ) ζ l * Volume.G 6 (3*κ) ζ l := by
    rw [Volume.G,Volume.G,← Real.exp_add]
    congr 1
    ring
  have h0 : Volume.G 6 (3*κ) 0 l = 1 := by simp [Volume.G,qI]
  rw [Mode.reg,add_zero,h0,mul_one,Volume.Freg,← mul_assoc,he]
  exact le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (Real.one_le_exp_iff.mpr (mul_nonneg ha (integral_nonneg fun _ => sq_nonneg _)))

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {J : A.S.rg.Shell} [NeZero a] [NeZero P.L]
  {Y : Finset (Volume.Site (a*P.L))}

theorem avg_periodic (law : GoodLaw A J a γ) {W : Volume.Activities (a*P.L)}
    (hm : Volume.Local W) (hb : 0 ≤ b) (hu : JetBd h (2*P.κ) Y (W Y) b) :
    JetBd h (4*P.κ) Y (avg γ (W Y)) (b * 2^Y.card) := by
  have ht : ∀ᵐ ζ ∂γ, ζ ∈ periodicSet (↑(a*P.L):ℝ) := by
    rw [Nat.cast_mul]
    exact law.1.2.2.2.2
  let α := fluctuationStrength P.L ε (3*P.κ')
  let R := fun ζ => ∏ i ∈ Y, Mode.joint.reg 6 (3*P.κ) α 0 ζ (lower P.L rep i)
  have hmR : Measurable (reg (4*P.κ) Y) := by
    refine Finset.measurable_prod Y fun i _ => ?_
    exact Volume.Reads.G (u := id) (x := Volume.block 0 (rep i))
      (fun x _ => Volume.eval_meas (DCutoff.euclid x)) _ _
  have hα : 0 ≤ α := by unfold α fluctuationStrength; have := P.κ'p; positivity
  have hr : reg (4*P.κ) Y ≤ᵐ[γ] R := by
    filter_upwards [ht] with ζ hz
    refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
    rw [← Volume.G_periodic hz (Volume.residue_lower Volume.reduce_rep i)]
    exact joint_zero P.κp hα _ _
  have hR := law.2.2.2 .joint 0 Y
  have hi := hR.1.mono_nonneg hmR.aestronglyMeasurable
    (Eventually.of_forall fun ζ => (Volume.reg_pos _ Y ζ).le) hr
  refine average P.κp ht hi ((integral_mono_ae hi hR.1 hr).trans (hR.2.trans_eq ?_)) ?_ hb hu
  · simp [Mode.cost,Volume.G,qI]
  intro ψ
  exact hm.eval (u := fun ζ => ψ+ζ) (fun x _ => measurable_const.add (Volume.eval_meas x))

end
end ConformalQFT.Lattice.Bridge.Gain
