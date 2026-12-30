import ConformalPhi4.Limit.MeasJet

open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {i : ℕ}

def boxOut (A : D.Dynamics P ε) (g μ : ℝ) (i r : ℕ) (X : Finset Blk) (φ : Sm) :=
  let eval := fun (w : Data A) Y => w Y (restrictSmooth A.S.rg.σ A.S.rg.hσ Y φ)
  Ins.gOut (Tch P.L) (blocks r)
    (fun x => Complex.exp (-eval (potentialAt A g μ i) {x})) (eval (A.bulkInput g μ i)) X

lemma box_out_meas (hc : A.Critical g μ) (i r : ℕ) (X : Finset Blk) :
    Measurable (boxOut A g μ i r X) := by
  obtain ⟨K,hK⟩ := hc.represents i
  unfold boxOut
  simp only [Ins.gOut,← hK]
  refine measurable_fun_sum _ fun a _ => Measurable.mul
    (measurable_fun_prod _ fun x _ => ?_) (measurable_fun_prod _ fun Y _ =>
      activity_restrictSmooth_measurable (K Y))
  have h : Regular (potentialAt A g μ i {x}) :=
    (A.trace_bound (X := {x}) (i := x.lev) (by simp)).potential_regular MeasurableSet.univ _ _ _
  obtain ⟨U,hu⟩ := h
  rw [← hu]
  exact Complex.continuous_exp.measurable.comp (activity_restrictSmooth_measurable U).neg

lemma box_out_line (hc : A.Critical g μ) (i r : ℕ) (X : Finset Blk) (u : Sm) :
    ContDiff ℝ 2 (fun t : ℝ => boxOut A g μ i r X (t • u)) := by
  obtain ⟨K,hK⟩ := hc.represents i
  simp only [boxOut,Ins.gOut,← hK,map_smul]
  refine ContDiff.sum fun a _ => ContDiff.mul
    (contDiff_prod fun x _ => ?_) (contDiff_prod fun Y _ => ?_)
  · have h : Regular (potentialAt A g μ i {x}) :=
      (A.trace_bound (X := {x}) (i := x.lev) (by simp)).potential_regular MeasurableSet.univ _ _ _
    obtain ⟨U,hu⟩ := h
    rw [← hu]
    exact (((U.smooth.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 9)).comp
      (contDiff_id.smul contDiff_const)).neg).cexp
  exact ((K Y).smooth.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 9)).comp (contDiff_id.smul contDiff_const)

lemma Terminal.nonzero (ht : Terminal A g μ C i) (he : C*ε < 1) :
    ∀ᶠ r in atTop, boxOut A g μ i r ∅ 0 ≠ 0 := by
  have hl : Layer ∅ := by simp [Layer]
  have hn : hole A g μ i ∅ ≠ 0 := by
    intro h
    have H := ht.close ∅ hl
    simp [h] at H; linarith
  filter_upwards [(ht.limit ∅ hl).eventually_ne hn] with r hr
  exact fun h => hr (div_eq_zero_iff.mpr (Or.inr h))

theorem Terminal.hole_meas (ht : Terminal A g μ C i) (he : C*ε < 1)
    (hc : A.Critical g μ) (hx : IsPoly P.L 0 X) (ho : origin 0 ∈ X) :
    Measurable (fun z => holeSecond A g μ i z X) := by
  let u := fun z : E3 => rootDir D (euclid z)
  let F := fun (r : ℕ) (z : E3) (t : ℝ) => boxRatio A g μ i X r (t • u z)
  have hm (r t) : Measurable (fun z => F r z t) :=
    ((box_out_meas hc i r X).div (box_out_meas hc i r ∅)).comp
      ((rootDir_meas D).const_smul (t:ℝ))
  let G := fun (r : ℕ) z => if boxOut A g μ i r ∅ 0 ≠ 0 then deriv (deriv (F r z)) 0 else 0
  have hg (r) : Measurable (G r) := by
    by_cases hr : boxOut A g μ i r ∅ 0 ≠ 0
    · simp only [G,if_pos hr]
      refine measurable_second (hm r) fun z => ?_
      change ContDiffAt ℝ 2 (fun t : ℝ => boxOut A g μ i r X (t • u z) / boxOut A g μ i r ∅ (t • u z)) 0
      simp only [div_eq_mul_inv]
      exact (box_out_line hc i r X (u z)).contDiffAt.mul
        ((box_out_line hc i r ∅ (u z)).contDiffAt.inv (by simpa using hr))
    simp only [G,if_neg hr]; exact measurable_const
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.mpr fun z => ?_)
  refine (ht.hole_second z hx ho).1.congr' ?_
  filter_upwards [ht.nonzero he] with r hr
  simp only [diag_second,G,if_pos hr]; rfl

end
end ConformalPhi4.Limit
