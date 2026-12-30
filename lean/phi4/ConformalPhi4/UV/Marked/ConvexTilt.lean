import ConformalPhi4.UV.Marked.Background

/-! 按独立的高斯分量作凸分解。一次只在一个分量上移位，
从而不需要让一个大场调节子随外源逐层加倍。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open BMS.FluctuationLaw
variable {u : Sm} {γ μ : Measure Sm} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
  {r : ℝ} {K : E3 → ℝ} {x y : Sm} {a b t p q : ℝ}

def gain (u y : Sm) (t : ℝ) := Real.exp (t^2 * ell u y / 2)

def Tilt (γ : Measure Sm) (u y : Sm) :=
  ∀ t : ℝ, Integrable (fun ζ => Real.exp (t*ell u ζ)) γ ∧
    ∀ F : Sm → ℝ, Measurable F →
      (∫ ζ, Real.exp (t*ell u ζ) * F ζ ∂γ) = gain u y t * ∫ ζ, F (ζ+t • y) ∂γ

lemma ell_add (hu : Cs u) (φ ψ : Sm) : ell u (φ+ψ) = ell u φ + ell u ψ := by
  have hi (ζ : Sm) : Integrable (fun x => (ζ:E3 → ℝ) x * (u:E3 → ℝ) x) :=
    ((sm_cont _).mul (sm_cont _)).integrable_of_hasCompactSupport hu.mul_left
  rw [ell,ell,ell,← integral_add (hi φ) (hi ψ)]
  exact integral_congr_ae (ae_of_all _ fun _ => add_mul ..)

lemma ell_smul (u φ : Sm) (t : ℝ) : ell u (t • φ) = t * ell u φ := by
  rw [ell,ell,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_assoc ..)

lemma smear_smul (u : Sm) (t : ℝ) (φ : Sm) :
    smearSource (t • u : Sm) φ = t * ell u φ := by
  rw [smearSource,ell_smear,smearSource,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_assoc ..)

lemma Inside.tilt (h : Inside γ K r) (hu : Cs u)
    (hs : ∀ z : E3, r < ‖z‖ → (u:E3 → ℝ) z = 0)
    (he : ∀ z : E3, (y:E3 → ℝ) z = ∫ v, (u:E3 → ℝ) v * K (v-z)) : Tilt γ u y := by
  intro t
  have hb := Ward1.BC.ofCont (sm_cont u) hu
  have hc : Ward1.BC ((t • u : Sm) : E3 → ℝ) := hb.const_mul t
  have hm (z : E3) : (∫ ζ, (ζ:E3 → ℝ) z * smearSource (t • u : Sm) ζ ∂γ) =
      ((t • y : Sm) : E3 → ℝ) z := by
    rw [h.1.moment hc]
    change _ = t * (y:E3 → ℝ) z
    rw [he,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    change (t * (u:E3 → ℝ) v) * _ = _
    by_cases hv : ‖v‖ ≤ r
    · rw [h.2 _ _ hv,mul_assoc]
    simp [hs _ (lt_of_not_ge hv)]
  have ht := h.1.translate hc hm
  have hv := h.1.variance hc _ hm
  have hg := h.1.source hc
  obtain ⟨hi,hx⟩ := Volume.exp_one hg.1 hg.2
  rw [hv,ell_smear,smear_smul,ell_smul,← mul_assoc,← sq] at hx
  simp_rw [smear_smul] at hi hx
  have ht' : γ.tilted (fun ζ => t*ell u ζ) = γ.map (fun ζ => ζ + t • y) := by
    rw [← funext (smear_smul u t)]; exact ht
  refine ⟨hi,fun F hF => ?_⟩
  have hy : Measurable fun ζ : Sm => ζ + t • y := measurable_id.add_const _
  rw [gain,← integral_map hy.aemeasurable hF.aestronglyMeasurable,← ht',integral_tilted,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [hx,smul_eq_mul]
  field_simp

variable {F : Sm → ℝ} {C : ℝ}
set_option linter.unusedSectionVars false in
lemma tilt_int (h : Tilt γ u x) (t : ℝ) (hm : Measurable F) (hb : ∀ z, |F z| ≤ C) :
    Integrable (fun ζ => Real.exp (t*ell u ζ) * F ζ) γ := by
  exact (h t).1.mul_bdd hm.aestronglyMeasurable (c := C) (ae_of_all _ hb)

lemma tilt_mix {δ : Measure Sm} [IsProbabilityMeasure δ] {z : Sm}
    (hx : Tilt γ u x) (hy : Tilt μ u y) (hz : Tilt δ u z)
    (he : δ = (μ.prod γ).map (fun v => v.2 + v.1)) (hu : Cs u)
    (hm : Measurable F) (hb : ∀ z, |F z| ≤ C) (hn : ∀ z, 0 ≤ F z)
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (hab : a+b=1) (hp : a*p=t) (hq : b*q=t) :
    gain u z t * (∫ ζ, F (ζ+t • z) ∂δ) ≤
      a * (gain u x p * ∫ ζ, F (ζ+p • x) ∂δ) +
      b * (gain u y q * ∫ ζ, F (ζ+q • y) ∂δ) := by
  let add : Sm × Sm → Sm := fun v => v.2+v.1
  have hA : Measurable add := measurable_snd.add measurable_fst
  have hF := hm.comp hA
  let E (s : ℝ) (ζ : Sm) := Real.exp (s*ell u ζ)
  have hi : Integrable (fun v => E p v.2 * F (add v)) (μ.prod γ) :=
    ((hx p).1.comp_snd μ).mul_bdd hF.aestronglyMeasurable (c := C) (ae_of_all _ fun _ => hb _)
  have hj : Integrable (fun v => E q v.1 * F (add v)) (μ.prod γ) :=
    ((hy q).1.comp_fst γ).mul_bdd hF.aestronglyMeasurable (c := C) (ae_of_all _ fun _ => hb _)
  have hi' : (∫ v, E p v.2 * F (add v) ∂μ.prod γ) =
      gain u x p * ∫ ζ, F (ζ+p • x) ∂δ := by
    have hm' : Measurable (fun ζ => F (ζ+p • x)) := hm.comp (measurable_id.add_const _)
    have hv : Integrable (fun v => F (add v+p • x)) (μ.prod γ) :=
      Integrable.of_bound (hm'.comp hA).aestronglyMeasurable C (ae_of_all _ fun _ => hb _)
    rw [integral_prod _ hi,he,integral_map hA.aemeasurable hm'.aestronglyMeasurable,
      integral_prod _ hv,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have ht := (hx p).2 (fun ζ => F (ζ+ω)) (hm.comp (measurable_id.add_const _))
    simpa only [add,E,add_right_comm _ (p • x) ω] using ht
  have hj' : (∫ v, E q v.1 * F (add v) ∂μ.prod γ) =
      gain u y q * ∫ ζ, F (ζ+q • y) ∂δ := by
    have hm' : Measurable (fun ζ => F (ζ+q • y)) := hm.comp (measurable_id.add_const _)
    have hv : Integrable (fun v => F (add v+q • y)) (μ.prod γ) :=
      Integrable.of_bound (hm'.comp hA).aestronglyMeasurable C (ae_of_all _ fun _ => hb _)
    rw [integral_prod_symm _ hj,he,integral_map hA.aemeasurable hm'.aestronglyMeasurable,
      integral_prod_symm _ hv,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have ht := (hy q).2 (fun ζ => F (ω+ζ)) (hm.comp (measurable_const.add measurable_id))
    simpa only [add,E,add_assoc] using ht
  have ht := tilt_int hz t hm hb
  rw [← (hz t).2 F hm,← hi',← hj',← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul a) (hj.const_mul b)]
  have hd : Integrable (fun ζ => E t ζ * F ζ) ((μ.prod γ).map add) := he ▸ ht
  rw [he,integral_map hA.aemeasurable hd.aestronglyMeasurable]
  refine integral_mono (hd.comp_measurable hA) ((hi.const_mul a).add (hj.const_mul b)) fun v => ?_
  have hh := convexOn_exp.2 (Set.mem_univ (p*ell u v.2)) (Set.mem_univ (q*ell u v.1)) ha hb' hab
  simp only [smul_eq_mul,← mul_assoc,hp,hq,← mul_add,← ell_add hu] at hh
  exact (mul_le_mul_of_nonneg_right hh (hn (add v))).trans_eq (by
    change (_ + _) * F (add v) = a * (E p v.2 * F (add v)) + b * (E q v.1 * F (add v))
    unfold E; ring)

end
end ConformalPhi4.Flow.FC.UV.Marked
