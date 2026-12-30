import ConformalPhi4.UV.Marked.Real

/-! 有限积分的正实外源比值，与特征泛函用同一个未扰动分母。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
variable {s : SD} {v : VB s} {j R : ℕ} {f : E3 → ℝ}

lemma exp_insertion (h : Tst f R) (hf : Continuous f)
    (hc : Bxk R ⊆ act (boxes s.L j) 0) (i : ℕ) (ψ : Sm) :
    v.B.ZO (boxes s.L j) v.B.V (fun φ => Real.exp (ell f φ)) i ψ =
      ∫ ζ, Real.exp (ell f (ζ+ψ)) * Real.exp (action v j (ζ+ψ)) ∂roll v j i := by
  obtain ⟨C,hC⟩ := absorbed v h hf hc
  induction i generalizing ψ with
  | zero =>
    rw [Bulk.ZO,roll,integral_dirac' (fun z =>
        Real.exp (ell f (z+ψ)) * Real.exp (action v j (z+ψ))) _
      (((h.meas.exp.mul (action_meas v j).exp).comp (measurable_id.add_const ψ)).stronglyMeasurable),
      zero_add,action,Real.exp_sum]
  | succ i ih =>
    rw [Bulk.ZO,roll_step v j i (F := fun z => Real.exp (ell f z) * Real.exp (action v j z))
      (h.meas.exp.mul (action_meas v j).exp) hC]
    exact integral_congr_ae (ae_of_all _ fun ω => ih _)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
  {D : DCutoff} {t : ℝ → ℝ}

def sourceRatio (H : Ready W w e) (O : Orbit P e) (n j : ℕ) (p : Test) :=
  let v := H.volumeData O
  let Ω := boxes P.L j
  v.B.ZO Ω v.B.V (fun φ => Real.exp (observe P e n p φ)) j 0 / v.B.Zi Ω v.B.V j 0

theorem value_eq (H : Ready W w e) (O : Orbit P e) (n : ℕ) {p : Test} (hp : HasCompactSupport p) :
    ∀ᶠ j in atTop, value H O n j p = sourceRatio H O n j p := by
  obtain ⟨R,hR⟩ := fU_tst (scalingDimension e) (inv_pos.mpr
    (pow_pos (zero_lt_one.trans P.L1) n)) hp
  filter_upwards [cover (W.data O.S) R] with j hj
  let v := H.volumeData O
  have hi := exp_insertion (v := v) hR (fU_cont ..) hj j 0
  unfold sourceRatio value lap law observe
  dsimp only
  erw [integral_tilted,partition,hi]
  simp only [add_zero,smul_eq_mul,div_mul_eq_mul_div,one_mul]
  rw [← integral_div]
  exact integral_congr_ae (ae_of_all _ fun φ => by dsimp; rw [mul_comm])

def RealEstimates (D : DCutoff) (t : ℝ → ℝ) (P : Plan N) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {W : Thresholds P} {w : Weights} (H : Ready W w ε)
    (O : Orbit P ε), O.S.D.g = t ε • D.bump → 0 < O.g → O.Ten →
    ∀ (ht : 0 < t ε) (B : (bump D (t ε) ht).Dynamics P ε) (m : ℝ),
      let g := (bump D (t ε) ht).center P.L ε
      B.Critical g m → Tracks O B g m →
        Bounded H O ∧ Compare H O (bump D (t ε) ht) g m

theorem RealEstimates.marked (h : RealEstimates D t P) : MarkedEstimates D t P := by
  filter_upwards [h] with ε hε
  intro W w H O hg hp ht ha B m g hc hlim
  obtain ⟨hb,he⟩ := hε H O hg hp ht ha B m hc hlim
  exact ⟨hb.exponential.grid.box,he.finite B.S.pos hb.exponential⟩

end
end ConformalPhi4.Flow.FC.UV.Marked
