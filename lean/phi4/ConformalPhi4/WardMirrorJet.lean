import ConformalPhi4.WardMirrorFields

/-! Reflection of the scalar and polarized components of the extraction jet. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Mirror
noncomputable section
open Flow Flow.FC Tiling Cluster Polymer Reblock Extraction Step Classical
set_option maxHeartbeats 700000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {i : Fin 3}
variable {K₁ K₀ Kv CL A A' κ κ' c γ G e gbar p δ η : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}

def JetRule (i : Fin 3) (a b : Fin 6 → ℂ) : Prop :=
  b 0 = a 0 ∧ b 1 = a 1 ∧ b 5 = a 5 ∧ ∀ j : Fin 3,
    b (j.castAdd 3 + 2) = if j = i then -a (j.castAdd 3 + 2) else a (j.castAdd 3 + 2)

lemma avg_smooth (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hl : 1 ≤ L) (hu : InStepRange L A A' κ c e gbar δ η u) (hx : IsPoly L 0 X) :
    ContDiff ℝ 9 (averagedR M.P (restrictSmooth σ hσ X) (u.R X)) := by
  obtain ⟨K,hK⟩ := hu.regular X hx
  have hf := le_polymerNorm hl le_rfl hx (fun X => fieldNorm (activityRadius c gbar) κ (u.R X))
  have ht := le_polymerNorm hl le_rfl hx (fun X => zeroFieldNorm (referenceRadius L e) (u.R X))
  rw [← hK] at hf ht ⊢
  exact (H.taylorFluctuation 0 X hx K (ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht.trans hu.zeroActivity),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf.trans hu.activity))⟩)).2.1

lemma direction (M : FluctuationLaw D) (u : StepInput σ hσ)
    (hs : RemainderSymmetry L 0 u.R) (hx : IsPoly L 0 X)
    {a b : Sm} (ha : reflectSmooth i a = b) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => averagedR M.P (restrictSmooth σ hσ (mirror i X))
      (u.R (mirror i X)) (t • restrictSmooth σ hσ (mirror i X) b)) 0 =
    iteratedDeriv j (fun t : ℝ => averagedR M.P (restrictSmooth σ hσ X)
      (u.R X) (t • restrictSmooth σ hσ X a)) 0 := by
  subst b
  congr 1
  funext t
  rw [averagedR,averagedR,integral_noise M i]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  dsimp only
  rw [← map_smul,← map_smul,← map_add,← map_add]
  have he : reflectSmooth i ζ + t • reflectSmooth i a = reflectSmooth i (ζ+t • a) := by ext r; rfl
  rw [he]
  exact hs.reflection X hx i _ _ (Rel.smooth i X _ _).related

lemma mixed (n : ℕ) (g m : ℂ) (ct : ℝ) (r₀ r₂ r₄ : ℂ) (v : Fin 3 → ℂ) (j : Fin 3) :
    remainderCoefficients n g m ct r₀ r₂ r₄ v (j.castAdd 3 + 2) =
      (Complex.exp ((n:ℂ) * (3*g*(ct:ℂ)^2 - m*ct))/(n:ℂ)) * v j := by
  fin_cases j <;> rfl

lemma scalar_eq (n : ℕ) (g m : ℂ) (ct : ℝ) (a b c : ℂ) (v w : Fin 3 → ℂ) :
    let f := remainderCoefficients n g m ct a b c
    f v 0 = f w 0 ∧ f v 1 = f w 1 ∧ f v 5 = f w 5 := ⟨rfl,rfl,rfl⟩

theorem jet_rule (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hl : 1 ≤ L) (hu : InStepRange L A A' κ c e gbar δ η u) (i : Fin 3) (hx : IsPoly L 0 X) :
    JetRule i (stepRCoef L e D.cov M.P u X) (stepRCoef L e D.cov M.P u (mirror i X)) := by
  have hconst : reflectSmooth i (cst 1) = cst 1 := by ext z; rfl
  have hc := direction M u hu.symmetry hx hconst
  have hcard : (mirror i X).card = X.card := card_image_of_injective X (inj i)
  unfold JetRule
  refine ⟨?_,?_,?_,?_⟩
  · simp only [stepRCoef,extractR,hcard,hc]; exact (scalar_eq _ _ _ _ _ _ _ _ _).1
  · simp only [stepRCoef,extractR,hcard,hc]; exact (scalar_eq _ _ _ _ _ _ _ _ _).2.1
  · simp only [stepRCoef,extractR,hcard,hc]; exact (scalar_eq _ _ _ _ _ _ _ _ _).2.2
  intro j
  split_ifs with he
  · subst j
    exact stepRCoef_reflect_mixed M u hu.symmetry i hx
      (hu.regular _ ((poly i).mpr hx)) (avg_smooth H hl hu hx)
  have hb : bar (mirror i X) j = bar X j := by
    rw [bar,bar,hcard,sum_image (f := fun x => (x.pos j : ℝ)) (inj i).injOn]
    simp [reflectBlock,he]
  have hf : reflectSmooth i (crdF j (bar X j)) = crdF j (bar (mirror i X) j) := by
    ext z
    change reflectE i z j - bar X j = z j - bar (mirror i X) j
    simp [reflectE_apply,hb,he]
  have hh : reflectSmooth i (cst 1 + crdF j (bar X j)) =
      cst 1 + crdF j (bar (mirror i X) j) := by
    rw [← hf,← hconst]; ext z; rfl
  have h₁ := direction M u hu.symmetry hx hf 2
  have h₂ := direction M u hu.symmetry hx hh 2
  simp only [map_add] at h₂
  simp only [stepRCoef,extractR,mixed,hcard,hc,h₁,h₂]

end
end ConformalPhi4.BMS.Mirror
