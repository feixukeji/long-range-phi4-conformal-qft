import ConformalPhi4.UV.Prefix.Uniform

/-! 振幅变化后的一阶展开仍可与原来同一个 φ 的试验比较。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open DCutoff Tiling BMS Volume Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {D : DCutoff} {ρ σ : Mollifier R3} {N : NoiseBasis ρ} {M : NoiseBasis σ}
    {P : Plan N} {Q : Plan M} {ε b g m C E : ℝ}

lemma bump_refA (D : DCutoff) (hb : 0 < b) (L e : ℝ) :
    (bump D b hb).refA L e = b^4 * D.refA L e := by
  let p := (3-e)/2
  let U := Cov141.PU p (D.shell : E3 → ℝ) 0 1
  let V := Cov141.PU p ((bump D b hb).shell : E3 → ℝ) 0 1
  have he (x : E3) : V x = b^2 * U x := by
    unfold V U Cov141.PU
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [shell_eq,shell_eq,bump_u]; ring
  have h (x : E3) : (L^p * V (L • x))^2 - (V x)^2 =
      b^4 * ((L^p * U (L • x))^2 - (U x)^2) := by rw [he,he]; ring
  change 36 * (∫ x, (L^p * V (L • x))^2 - (V x)^2) =
    b^4 * (36 * (∫ x, (L^p * U (L • x))^2 - (U x)^2))
  simp_rw [h,integral_const_mul]
  ring

lemma bump_center (D : DCutoff) (hb : 0 < b) (L e : ℝ) :
    (bump D b hb).center L e = D.center L e / b^4 := by
  rw [center,center,bump_refA]
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma bump_probe (D : DCutoff) (hb : 0 < b) (t : ℝ) (a : ℕ) [NeZero a] :
    probeAt (bump D b hb) t a = b • probeAt D t a := by
  apply Subtype.ext
  funext x
  change (∑' z : Volume.Grid, t * (b * (D.bump : E3 → ℝ) (x+DCutoff.move a z))) =
    b * (∑' z : Volume.Grid, t * (D.bump : E3 → ℝ) (x+DCutoff.move a z))
  rw [← tsum_mul_left]
  exact tsum_congr fun z => mul_left_comm ..

lemma bump_response (D : DCutoff) (hb : 0 < b) (Δ g m : ℝ) (L n q : ℕ) (γ : Measure Sm) (t : ℝ) :
    response (bump D b hb) Δ (g/b^4) (m/b^2) L n q (γ.map fun φ => b • φ) t =
      response D Δ g m L n q γ t := by
  let D' := bump D b hb
  let a := DCutoff.side L n q
  have h (v : Sm) : partition D' Δ (g/b^4) (m/b^2) a (γ.map fun φ => b • φ) (b • v) =
      partition D Δ g m a γ v := by
    have hm : Measurable (fun φ : Sm => b • φ) := measurable_const_smul _
    have hv : Measurable (fun φ : Sm => φ + b • v) := measurable_id.add_const _
    rw [partition,partition,integral_map (f := fun φ => Real.exp (-D'.V Δ (g/b^4) (m/b^2) a (φ + b • v))) hm.aemeasurable
      (((D'.measurable_V Δ (g/b^4) (m/b^2) a).comp hv).neg.exp.aestronglyMeasurable)]
    exact integral_congr_ae (ae_of_all _ fun φ => by simp only [D',← smul_add,bump_V])
  have hz := h 0
  rw [smul_zero] at hz
  simp only [response,background,bump_probe,map_smul]
  rw [hz,h]

lemma bump_change (hb : 0 < b) (A : (bump D b hb).Dynamics P ε) (g m t : ℝ) (n : ℕ) :
    changeAt A g m n t = firstOrder (b^4 * quartic A g m n) (b^2 * massTerm A g m n)
      (D.P (scalingDimension ε) 0 1 0) (powerInt D 2) (powerInt D 4) t := by
  simp only [changeAt,firstOrder,bump_P,powerInt_bump]
  ring

theorem paired_mass (hb : 0 < b) (hl : P.L = Q.L) (hd : ∃ x, D.g x ≠ 0)
    (h : AtDepth D Q ε C) (h' : AtDepth (bump D b hb) P ε E)
    (A : D.Dynamics Q ε) (B : (bump D b hb).Dynamics P ε)
    (hg : 0 < g) (hc : A.Critical g m) (n : ℕ) (hn : Through B (g/b^4) (m/b^2) n) :
    let c := min (powerInt D 2) (powerInt D 4)
    let K := max M.K₁ (max C E)
    b^2 * |massTerm B (g/b^4) (m/b^2) n| ≤ ((6*K+3)*(K/c)+Q.C) * ε^2 := by
  let c := min (powerInt D 2) (powerInt D 4)
  let K := max M.K₁ (max C E)
  have hp : 0 < c := lt_min (powerInt_pos hd (by decide)) (powerInt_pos hd (by decide))
  have hK : 0 ≤ K := M.kp.le.trans (le_max_left _ _)
  obtain ⟨q,hq,hq'⟩ := ((h A _ _ hg n (fun i _ => hc.1 i)).and
    (h' B _ _ (div_pos hg (by positivity)) n hn)).exists
  obtain ⟨γ,hγ⟩ := D.exists_gaussian (scalingDimension ε) Q.odd.pos n q
  rw [hl] at hq'
  have ht : TwoTests ε K c (b^4 * quartic B (g/b^4) (m/b^2) n)
      (b^2 * massTerm B (g/b^4) (m/b^2) n) (quartic A g m n) (massTerm A g m n) := by
    refine ⟨_,_,_,response D (scalingDimension ε) g m Q.L n q γ,
      (wick_bound A).trans (le_max_left _ _),min_le_left _ _,min_le_right _ _,fun u hu => ?_⟩
    have he := hq' _ (bump_gaussian hb hγ) u hu
    rw [bump_response,bump_change] at he
    exact ⟨he.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C E).trans (le_max_right ..)) (sq_nonneg _)),
      (hq _ hγ u hu).trans (mul_le_mul_of_nonneg_right
        ((le_max_left C E).trans (le_max_right ..)) (sq_nonneg _))⟩
  have hm := hc.2.2.1 n
  rw [Real.rpow_two] at hm
  have hu := abs_sub_le (b^2 * massTerm B (g/b^4) (m/b^2) n) (massTerm A g m n) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg b)] at hu
  exact hu.trans ((add_le_add (ht.separate hp hK).2 hm).trans_eq (add_mul ..).symm)

end
end ConformalPhi4.Flow.FC.UV
