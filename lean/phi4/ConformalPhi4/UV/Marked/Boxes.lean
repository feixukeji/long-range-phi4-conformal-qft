import ConformalPhi4.UV.Marked.Grid

/-! 逐层揭示的内部噪声给出 Sm 上的一个真正概率律。
这里空间窗口随 j 增长，所有层的末场都取零。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {s : SD} (v : VB s) (j : ℕ)

abbrev noise (i : ℕ) := (v.B.N i).fs (v.B.cells (boxes s.L j) i)

def roll : ℕ → Measure Sm
  | 0 => Measure.dirac 0
  | i+1 => ((v.B.N i).P.prod (roll i)).map (fun p => p.2 + noise v j i p.1)

instance roll_prob (i : ℕ) : IsProbabilityMeasure (roll v j i) := by
  induction i with
  | zero => rw [roll]; infer_instance
  | succ i ih =>
    rw [roll]
    exact Measure.isProbabilityMeasure_map
      (measurable_snd.add (((v.B.N i).fs_meas _).comp measurable_fst)).aemeasurable

lemma roll_step (i : ℕ) {F : Sm → ℝ} (hm : Measurable F)
    {C : ℝ} (hb : ∀ ζ, |F ζ| ≤ C) (ψ : Sm) :
    (∫ ζ, F (ζ+ψ) ∂roll v j (i+1)) =
      ∫ ω, ∫ ζ, F (ζ+(noise v j i ω+ψ)) ∂roll v j i ∂(v.B.N i).P := by
  let f := fun p : (v.B.N i).Ω × Sm => p.2 + noise v j i p.1
  have hf : Measurable f :=
    measurable_snd.add (((v.B.N i).fs_meas _).comp measurable_fst)
  have hu : Measurable (fun φ : Sm => F (φ+ψ)) := hm.comp (measurable_id.add_const _)
  have hi : Integrable (fun p => F (f p + ψ)) ((v.B.N i).P.prod (roll v j i)) :=
    Integrable.of_bound (hu.comp hf).aestronglyMeasurable C (ae_of_all _ fun p => hb _)
  rw [roll,integral_map hf.aemeasurable hu.aestronglyMeasurable,integral_prod _ hi]
  simp only [f,add_assoc]

def action (φ : Sm) := ∑ x ∈ act (boxes s.L j) 0, -v.B.V x φ

theorem action_meas : Measurable (action v j) :=
  Finset.measurable_sum _ fun x _ => (v.B.nice_V x).meas.neg

def cost := Real.exp (((act (boxes s.L j) 0).card:ℝ) * (v.A₀^2/(2*v.g₀)+v.A₀))

lemma action_bound (φ : Sm) : |Real.exp (action v j φ)| ≤ cost v j := by
  rw [abs_of_pos (Real.exp_pos _),cost,Real.exp_le_exp,action,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [v.Veq]
  have hl := V_lo (P := v.P) s.odd v.g0 (v.good x.lev) x φ
  have hn := mul_nonneg (half_pos v.g0).le (en_nonneg (Δ := v.P.dφ) (L := s.L) φ x)
  linarith

def law := (roll v j j).tilted (action v j)

instance law_prob : IsProbabilityMeasure (law v j) :=
  isProbabilityMeasure_tilted (Integrable.of_bound (action_meas v j).exp.aestronglyMeasurable
    (cost v j) (ae_of_all _ (action_bound v j)))

lemma partition (i : ℕ) (ψ : Sm) :
    v.B.Zi (boxes s.L j) v.B.V i ψ =
      ∫ ζ, Real.exp (action v j (ζ+ψ)) ∂roll v j i := by
  induction i generalizing ψ with
  | zero =>
    rw [Bulk.Zi,roll,integral_dirac' (fun z => Real.exp (action v j (z+ψ))) _
      (((action_meas v j).comp (measurable_id.add_const ψ)).exp.stronglyMeasurable),
      zero_add,action,Real.exp_sum]
  | succ i ih =>
    rw [Bulk.Zi,roll_step v j i (F := fun z => Real.exp (action v j z))
      (action_meas v j).exp (action_bound v j)]
    exact integral_congr_ae (ae_of_all _ fun ω => ih _)

lemma insertion {G : Sm → ℝ} (hm : Measurable G) (h₀ : ∀ φ, 0 ≤ G φ)
    (h₁ : ∀ φ, G φ ≤ 1) (i : ℕ) (ψ : Sm) :
    v.B.ZO (boxes s.L j) v.B.V G i ψ =
      ∫ ζ, G (ζ+ψ) * Real.exp (action v j (ζ+ψ)) ∂roll v j i := by
  have hb (φ) : |G φ * Real.exp (action v j φ)| ≤ cost v j := by
    rw [abs_mul,abs_of_nonneg (h₀ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h₁ _)).trans (action_bound v j φ)
  induction i generalizing ψ with
  | zero =>
    rw [Bulk.ZO,roll,integral_dirac' (fun z => G (z+ψ) * Real.exp (action v j (z+ψ))) _
      (((hm.mul (action_meas v j).exp).comp (measurable_id.add_const ψ)).stronglyMeasurable),
      zero_add,action,Real.exp_sum]
  | succ i ih =>
    rw [Bulk.ZO,roll_step v j i (F := fun z => G z * Real.exp (action v j z))
      (hm.mul (action_meas v j).exp) hb]
    exact integral_congr_ae (ae_of_all _ fun ω => ih _)

variable {f : E3 → ℝ} {R : ℕ}

lemma cos_eq (h : Tst f R) (c : ℝ) :
    ∫ φ, Oc f c φ ∂law v j = ratio v f c j := by
  rw [law,integral_tilted,ratio,partition,insertion v j (h.Oc_meas c) (Oc0 c) (Oc1 c)]
  simp only [add_zero,smul_eq_mul,div_mul_eq_mul_div]
  rw [← integral_div]
  exact integral_congr_ae (ae_of_all _ fun φ => by dsimp; rw [mul_comm])

theorem char_eq (h : Tst f R) :
    finiteChar v f j = ∫ φ, Complex.exp (Complex.I * (ell f φ : ℂ)) ∂law v j := by
  rw [read_identity h,cos_eq v j h,cos_eq v j h]; rfl

end
end ConformalPhi4.Flow.FC.UV.Marked
