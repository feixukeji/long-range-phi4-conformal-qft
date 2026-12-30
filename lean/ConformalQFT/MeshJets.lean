import ConformalQFT.MeshSmoothLaw

/-! Schur and trace bounds in the coordinate system of the block
Sobolev norms. The same constants work for all partial derivatives
through order ten and for every depth. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ProbabilityTheory ConformalPhi4 Flow Flow.FC BMS
open DCutoff
open scoped ContDiff SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 1300000

def jetCov (K : 𝓢(ℝ,ℝ)) (F : ℝ → ℝ) (s L : ℝ) (k : ℕ) (a : MultiIndex) :=
  partialCov K (spacing L k) (Shell.fluctuation F s ((3-2*s)/2) L k) a a

def rowFactor (s L : ℝ) (a : MultiIndex) := if a = 0 then L^(2*s) else 1

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

lemma rowFactor_ge {s L : ℝ} (he : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 1 ≤ L)
    (a : MultiIndex) : 1 ≤ rowFactor s L a := by
  unfold rowFactor
  split
  · exact Real.one_le_rpow hl (by linarith [he.1])
  · exact le_rfl

private lemma rowFactor_eq (s L : ℝ) (a : MultiIndex) :
    (if 2 ≤ (wd a).length + (wd a).length then (1:ℝ) else L^(2*s)) = rowFactor s L a := by
  by_cases ha : a = 0
  · simp [ha,rowFactor,wd_len]
  have h : 0 < (wd a).length := by
    rw [wd_len]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    fin_cases i <;> simp at hi <;> omega
  rw [if_pos (by omega),rowFactor,if_neg ha]

include hs hr hB hF hn in
theorem jet_bound :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ, ∀ a ∈ mi 10,
      let c := jetCov K F s L k a
      Continuous (Function.uncurry c) ∧ (∀ x y, |c x y| ≤ C) ∧
      ∀ x, Integrable (c x) ∧ (∫ y, |c x y|) ≤ C * rowFactor s L a := by
  have hl (a : ↥(mi 10)) : (wd a.val).length ≤ 10 := by
    rw [wd_len]
    exact mem_mi.mp a.property
  choose A hp hA using fun a : ↥(mi 10) =>
    fluctuation_schur hs hr hB hF hn _ _ (hl a) (hl a)
  have hne : Nonempty ↥(mi 10) := ⟨zeroIndex _⟩
  obtain ⟨a₀,_,ha₀⟩ := Finset.univ.exists_max_image A Finset.univ_nonempty
  refine ⟨A a₀,hp a₀,fun s he L hl k a ha => ?_⟩
  let i : ↥(mi 10) := ⟨a,ha⟩
  let c := mixed _ _ (axes a) (axes a)
    (liftCov K (spacing L k) (Shell.fluctuation F s ((3-2*s)/2) L k))
  have h := hA i s he L hl k (axes a) (axes a) (fun j => (axes_norm a j).le)
    (fun j => (axes_norm a j).le)
  have hb := ha₀ i (Finset.mem_univ _)
  refine ⟨partialCov_continuous hs _ _ _ _,fun x y =>
    (h.1 (euclid x) (euclid y)).trans hb,fun x => ?_⟩
  obtain ⟨hi,hu⟩ := h.2.2 (euclid x)
  have hm := PiLp.volume_preserving_toLp (Fin 3)
  refine ⟨hm.integrable_comp_of_integrable hi,?_⟩
  change (∫ y : E3, |c (euclid x) (WithLp.toLp 2 y)|) ≤ _
  rw [hm.integral_comp (MeasurableEquiv.toLp 2 E3).measurableEmbedding
    (fun y => |c (euclid x) y|)]
  rw [rowFactor_eq] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right hb (zero_le_one.trans (rowFactor_ge he hl _)))

end
end ConformalQFT.Lattice.Mesh
