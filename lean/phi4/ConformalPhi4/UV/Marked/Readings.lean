import ConformalPhi4.UV.Marked.Samples
import ConformalPhi4.Volume.JetWindow

open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Coupling
open scoped ENNReal
set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {A : D.Dynamics P e} {g μ : ℝ} {J : O.S.rg.Shell}
  {X : Finset Blk} {f : Test} {R M : ℝ}
variable {n j r s d : ℕ} {u v : ℕ → Sm}

def refK (A : D.Dynamics P e) (g μ : ℝ) (n : ℕ) (X : Finset Blk) (φ : Sm) :=
  (Volume.evalData A (A.bulkInput g μ n) X φ).re

lemma Pair.jet (h : Pair O A g μ) (hx : IsPoly P.L 0 X)
    {φ ψ : Sm} (hp : six M φ) (hq : six M ψ)
    {δ : ℝ} (hd : 0 < δ) (hs : six δ (φ-ψ)) (n : ℕ) :
    |refK A g μ n X φ-refK A g μ n X ψ| ≤
    δ * (A.S.rg.h⁻¹ * (bulkCost A * Real.exp (X.card * (P.κ * ((mi 6).card * M^2))))) := by
  obtain ⟨Y,hY⟩ := h.crit.represents n
  have hb := A.S.pos
  have h₁ := P.Ap
  have h₂ := P.Cp
  have hn : fieldNorm A.S.rg.h P.κ (A.bulkInput g μ n X) ≤ ENNReal.ofReal (bulkCost A) := by
    apply (le_polymerNorm P.odd.pos le_rfl hx (fun X =>
      fieldNorm A.S.rg.h P.κ (A.bulkInput g μ n X))).trans
    unfold bulkCost
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (h.crit.input_bounds h.unit n).1
  have hr : Regular (A.bulkInput g μ n X) := ⟨Y X,congrFun hY X⟩
  unfold refK
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (jet_lipschitz hr (h_positive A) P.κp.le
    (by unfold bulkCost; positivity) hn (hq.reg P X) (hp.reg P X) hd (hs.dist hd.le X))

lemma Pair.readK (h : Pair O A g μ) (hs : Samples u v) (X : Finset Blk) :
    Same (fun n => O.kReal n X (u n)) (fun n => refK A g μ n X (v n)) := by
  by_cases hx : IsPoly P.L 0 X
  swap
  · have ho (n : ℕ) : O.kReal n X (u n) = 0 := by
      exact congrArg Complex.re (stepInputK_supported (O.D n).C (O.adm n).support X hx (restrictSmooth O.S.rg.σ O.S.rg.hσ X (u n)))
    have ha (n : ℕ) : refK A g μ n X (v n) = 0 := by
      exact congrArg Complex.re (stepInputK_supported _ (h.crit.adm n).support X hx _)
    simp_rw [ho,ha]
    exact Same.const _
  obtain ⟨M,hM,hm,ha⟩ := hs
  obtain ⟨J,hj,hJ⟩ := h.shell
  let G := Real.exp (X.card * (P.κ * ((mi 6).card * M^2)))
  let B := A.S.rg.h⁻¹ * (bulkCost A * G)
  have hb : 0 ≤ B := by
    have := P.Cp; have := P.Ap; have := A.S.pos; have := h_positive A
    unfold B bulkCost G; positivity
  have hg : 0 < G := Real.exp_pos _
  apply Same.approx
  intro δ hd
  let d := δ/(G+B+1)
  have hp : 0 < d := by unfold d; positivity
  obtain ⟨φ,hφ,hp'⟩ := ha d hp
  obtain ⟨z,hz⟩ := along (bulk_limit A 0 X (Limit.restrict A X φ)) h.crit h.pos
  have hz' : Tendsto (fun n => refK A g μ n X φ) atTop (𝓝 z.re) :=
    (Complex.continuous_re.tendsto _).comp hz
  refine ⟨z.re,?_⟩
  filter_upwards [hp',Metric.tendsto_nhds.mp hz' d hp,
    bulk_distance h.tr h.crit h.unit hj h.smooth hJ hp] with n hn hv hu
  rw [Real.dist_eq] at hv
  have hw : |O.kReal n X (u n) - refK A g μ n X (u n)| ≤ d * G := by
    unfold Orbit.kReal refK
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((hu X hx (Limit.restrict A X (u n))).trans
      (mul_le_mul_of_nonneg_left ((hm n).1.reg P X) hp.le))
  have ht : d*G + (d*B + d) = δ := by
    rw [show d*G + (d*B+d) = d*(G+B+1) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  constructor
  · refine (abs_sub_le _ _ _).trans ((add_le_add hw
      ((abs_sub_le _ _ _).trans (add_le_add (h.jet hx (hm n).1 hφ hp hn.1 n) hv.le))).trans_eq ht)
  refine (abs_sub_le _ _ _).trans ((add_le_add (h.jet hx (hm n).2 hφ hp hn.2 n) hv.le).trans ?_)
  exact (le_add_of_nonneg_left (mul_nonneg hp.le hg.le)).trans_eq ht

lemma Pair.readV (h : Pair O A g μ) (hs : Samples u v) {x : Blk} (hx : x.lev = 0) :
    Same (fun n => O.fineV n x (u n)) (fun n => refV A g μ n x (v n)) := by
  have hp := hs.point
  obtain ⟨B,_,hb,_⟩ := hs
  exact h.potential hp (fun n z => ⟨(hb n).1.val z,(hb n).2.val z⟩) hx

end
end ConformalPhi4.Flow.FC.UV.Marked
