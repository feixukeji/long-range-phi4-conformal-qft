import ConformalPhi4.UV.Marked.Bounded

/-! 单层源的增量代价。b≤1/2 时由凸性在三个参数之间插值，
故分解时只需原有前缀的二倍源及单层的正负 b⁻¹ 倍源。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open ProbabilityTheory
variable {b : ℝ}

lemma exp_blend (hb : 0 < b) (hb' : b ≤ 1/2) (x y : ℝ) :
    Real.exp (x+y) ≤ Real.exp x + b * (Real.exp (2*x) + Real.exp (b⁻¹*y)) := by
  have hc := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ ((2*x+b⁻¹*y)/2))
    (by linarith : 0 ≤ 1-2*b) (by positivity : 0 ≤ 2*b) (by ring)
  have hm := convexOn_exp.2 (Set.mem_univ (2*x)) (Set.mem_univ (b⁻¹*y))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc hm
  rw [show (1-2*b)*x+2*b*((2*x+b⁻¹*y)/2)=x+y by field_simp; ring] at hc
  rw [show 1/2*(2*x)+1/2*(b⁻¹*y)=(2*x+b⁻¹*y)/2 by ring] at hm
  linarith only [hc,mul_le_mul_of_nonneg_left hm hb.le,mul_pos hb (Real.exp_pos x)]

lemma exp_diff (hb : 0 < b) (hb' : b ≤ 1/2) (x y : ℝ) :
    |Real.exp (x+y)-Real.exp x| ≤ b * (Real.exp (2*x) +
      (Real.exp (b⁻¹*y) + Real.exp (-b⁻¹*y))) := by
  have hh := convexOn_exp.2 (Set.mem_univ (x+y)) (Set.mem_univ (x+ -y))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show 1/2*(x+y)+1/2*(x+ -y)=x by ring] at hh
  have hn := exp_blend hb hb' x (-y)
  rw [mul_neg,← neg_mul] at hn
  rw [abs_le]
  constructor
  · linarith only [hh,hn,mul_pos hb (Real.exp_pos (b⁻¹*y))]
  linarith only [exp_blend hb hb' x y,mul_pos hb (Real.exp_pos (-b⁻¹*y))]

variable {u x y z : Sm} {γ μ δ : Measure Sm} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure δ] {F : Sm → ℝ} {C : ℝ}

def read (γ : Measure Sm) (u x : Sm) (p : ℝ) (F : Sm → ℝ) :=
  gain u x p * ∫ ζ, F (ζ+p • x) ∂γ

lemma tilt_distance (hx : Tilt γ u x) (hy : Tilt μ u y) (hz : Tilt δ u z)
    (he : δ = (μ.prod γ).map (fun v => v.2 + v.1)) (hu : Cs u)
    (hm : Measurable F) (hc : ∀ z, |F z| ≤ C) (hn : ∀ z, 0 ≤ F z)
    (hb : 0 < b) (hb' : b ≤ 1/2) :
    |read δ u z 1 F - read δ u x 1 F| ≤ b *
      (read δ u x 2 F + (read δ u y b⁻¹ F + read δ u y (-b⁻¹) F)) := by
  let add : Sm × Sm → Sm := fun v => v.2+v.1
  have hA : Measurable add := measurable_snd.add measurable_fst
  have hF := hm.comp hA
  let E (s : ℝ) (ζ : Sm) := Real.exp (s*ell u ζ)
  let X (p : ℝ) (v : Sm × Sm) := E p v.2 * F (add v)
  let Y (p : ℝ) (v : Sm × Sm) := E p v.1 * F (add v)
  let Z (v : Sm × Sm) := E 1 (add v) * F (add v)
  have hi (p : ℝ) : Integrable (X p) (μ.prod γ) :=
    ((hx p).1.comp_snd μ).mul_bdd hF.aestronglyMeasurable (c := C) (ae_of_all _ fun _ => hc _)
  have hj (q : ℝ) : Integrable (Y q) (μ.prod γ) :=
    ((hy q).1.comp_fst γ).mul_bdd hF.aestronglyMeasurable (c := C) (ae_of_all _ fun _ => hc _)
  have hi' (p : ℝ) : read δ u x p F = ∫ v, X p v ∂μ.prod γ := by
    have hm' : Measurable (fun ζ => F (ζ+p • x)) := hm.comp (measurable_id.add_const _)
    have hv : Integrable (fun v => F (add v+p • x)) (μ.prod γ) :=
      Integrable.of_bound (hm'.comp hA).aestronglyMeasurable C (ae_of_all _ fun _ => hc _)
    rw [read,integral_prod _ (hi p),he,integral_map hA.aemeasurable hm'.aestronglyMeasurable,
      integral_prod _ hv,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have ht := (hx p).2 (fun ζ => F (ζ+ω)) (hm.comp (measurable_id.add_const _))
    simpa only [add,E,X,add_right_comm _ (p • x) ω] using ht.symm
  have hj' (q : ℝ) : read δ u y q F = ∫ v, Y q v ∂μ.prod γ := by
    have hm' : Measurable (fun ζ => F (ζ+q • y)) := hm.comp (measurable_id.add_const _)
    have hv : Integrable (fun v => F (add v+q • y)) (μ.prod γ) :=
      Integrable.of_bound (hm'.comp hA).aestronglyMeasurable C (ae_of_all _ fun _ => hc _)
    rw [read,integral_prod_symm _ (hj q),he,integral_map hA.aemeasurable hm'.aestronglyMeasurable,
      integral_prod_symm _ hv,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have ht := (hy q).2 (fun ζ => F (ω+ζ)) (hm.comp (measurable_const.add measurable_id))
    simpa only [add,E,Y,add_assoc] using ht.symm
  have hd : Integrable (fun ζ => E 1 ζ * F ζ) ((μ.prod γ).map add) := he ▸ tilt_int hz 1 hm hc
  have hZ : Integrable Z (μ.prod γ) := hd.comp_measurable hA
  have hZ' : read δ u z 1 F = ∫ v, Z v ∂μ.prod γ := by
    rw [read,← (hz 1).2 F hm,he,integral_map hA.aemeasurable hd.aestronglyMeasurable]
  erw [hZ',hi',hi',hj',hj',← integral_sub hZ (hi 1),← integral_add (hj _) (hj _),
    ← integral_add (hi 2) ((hj b⁻¹).add (hj (-b⁻¹))),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hZ.sub (hi 1)).abs
    (((hi 2).add ((hj b⁻¹).add (hj (-b⁻¹)))).const_mul b) fun v => ?_)
  change |Z v-X 1 v| ≤ b*(X 2 v+(Y b⁻¹ v + Y (-b⁻¹) v))
  unfold Z X Y E
  rw [one_mul,one_mul,← sub_mul,abs_mul,abs_of_nonneg (hn _),show add v = v.2+v.1 from rfl,
    ell_add hu]
  exact (mul_le_mul_of_nonneg_right (exp_diff hb hb' _ _) (hn _)).trans_eq (by ring)

end
end ConformalPhi4.Flow.FC.UV.Marked
