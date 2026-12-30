import ConformalPhi4.Volume.Step
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.Floor

/-! The centred fundamental cell need not end at block faces. Split the
cutoff action by the residue of the nearest block centre, including both
pieces of a boundary block when the period is even. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Extraction Polymer Classical

variable {a L : ℕ}

def nearest (x : R3) : Grid := fun i => ⌊x i + 1/2⌋
def tile (i : Site a) : Set R3 := {x | reduce a (nearest x) = i}

lemma tile_meas (i : Site a) : MeasurableSet (tile i) := by
  have hm : Measurable nearest := measurable_pi_lambda _ fun k =>
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).measurable).add_const (1/2:ℝ)).floor
  exact hm (Set.to_countable {u : Grid | reduce a u = i}).measurableSet

lemma nearest_bound (x : R3) (i) : |x i - (nearest x i : ℝ)| ≤ 1/2 := by
  have hu := Int.floor_le (x i + 1/2)
  have hl := Int.lt_floor_add_one (x i + 1/2)
  unfold nearest
  rw [abs_le]
  constructor <;> linarith

lemma tile_region [NeZero a] [NeZero L] (ho : Odd L) (i : Site (a*L)) :
    tile i ⊆ region L {parent a L i} := by
  intro x hx
  change reduce (a*L) (nearest x) = i at hx
  refine ⟨ConformalPhi4.Lattice.par L (nearest x),by rw [← hx,parent_reduce]; simp,?_⟩
  intro j
  have h : 2 * |(nearest x j : ℝ) - L * ((ConformalPhi4.Lattice.par L (nearest x) j : ℤ) : ℝ)| ≤
      (L:ℝ)-1 := by
    exact_mod_cast (show 2 * |nearest x j - (L:ℤ)*ConformalPhi4.Lattice.par L (nearest x) j| ≤
      (L:ℤ)-1 from Tiling.par_bound ho _)
  linarith [nearest_bound x j,abs_sub_le (x j) (nearest x j : ℝ)
    ((L:ℝ) * (ConformalPhi4.Lattice.par L (nearest x) j : ℝ))]

def density (g m c : ℝ) (φ : Sm) (x : R3) :=
  g * wick4 c (eval φ x) + m * wick2 c (eval φ x)

def action (g m c : ℝ) (φ : Sm) (i : Site a) :=
  ∫ x in cell a ∩ tile i, density g m c φ x

def bare (g m c : ℝ) (φ : Sm) (i : Site a) : ℂ := Real.exp (-action g m c φ i)

lemma cell_integrable {u : R3 → ℝ} (hu : Continuous u) (r : ℝ) :
    IntegrableOn u (cell r) := by
  let s := Set.Icc (fun _ : Fin 3 => -(r/2)) (fun _ => r/2)
  have ht := (show IsCompact s from isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine (hu.continuousOn.integrableOn_compact ht).mono_set ?_
  intro x hx
  exact ⟨WithLp.ofLp x,⟨fun i => (hx i).1, fun i => (hx i).2.le⟩,rfl⟩

lemma density_cont (g m c : ℝ) (φ : Sm) : Continuous (density g m c φ) := by
  have he := eval_cont φ
  unfold density wick4 wick2
  fun_prop

theorem sum_action [NeZero a] (D : DCutoff) (Δ g m : ℝ) (φ : Sm) :
    (∑ i : Site a, action g m (D.P Δ 0 1 0) φ i) = D.V Δ g m a φ := by
  let u := density g m (D.P Δ 0 1 0) φ
  have hi : Integrable u (volume.restrict (cell a)) := cell_integrable (density_cont ..) _
  have h (i : Site a) : action g m (D.P Δ 0 1 0) φ i = ∫ x in cell a, (tile i).indicator u x :=
    (setIntegral_indicator (tile_meas i)).symm
  simp_rw [h]
  rw [← integral_finsetSum _ (fun i _ => hi.indicator (tile_meas i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change ∑ i : Site a, (tile i).indicator u x = u x
  rw [sum_eq_single_of_mem (reduce a (nearest x)) (mem_univ _)]
  · exact Set.indicator_of_mem (show x ∈ tile (reduce a (nearest x)) from rfl) _
  intro y _ hy
  exact Set.indicator_of_notMem (show x ∉ tile y from Ne.symm hy) _

lemma gas_empty_activity {ι R : Type*} [CommRing R] (T : ι → ι → Prop) (Λ : Finset ι)
    (v : ι → R) : gasOn T Λ v 0 = ∏ i ∈ Λ, v i := by
  have he : (∅ : Finset (Finset ι)) ∈ fams T Λ := mem_fams.mpr
    ⟨by simp,by simp [Fam]⟩
  rw [gasOn,sum_eq_single_of_mem ∅ he]
  · simp [U]
  intro A _ hA
  obtain ⟨Y,hY⟩ := nonempty_iff_ne_empty.mpr hA
  exact mul_eq_zero_of_right _ (prod_eq_zero hY rfl)

theorem bare_Z [NeZero a] (D : DCutoff) (Δ g m : ℝ) (φ : Sm) :
    Z (bare (a := a) g m (D.P Δ 0 1 0) φ) 0 = (Real.exp (-D.V Δ g m a φ) : ℂ) := by
  rw [Z,gas_empty_activity]
  unfold bare
  rw [← Complex.ofReal_prod,← Real.exp_sum,sum_neg_distrib,sum_action D]

theorem bare_bound {g : ℝ} (hg : 0 < g) (m c : ℝ) (i : Site a) :
    ∃ C : ℝ, ∀ φ, ‖bare g m c φ i‖ ≤ C := by
  let B := (|m| + 6*g*|c|)^2/(4*g) + 3*g*c^2 + |m| * |c|
  refine ⟨Real.exp (-(∫ _ in cell a ∩ tile i, -B)),fun φ => ?_⟩
  rw [bare,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp,neg_le_neg_iff]
  exact integral_mono ((cell_integrable continuous_const a).mono_set Set.inter_subset_left)
    ((cell_integrable (density_cont _ _ _ _) a).mono_set Set.inter_subset_left)
    (fun _ => CutMeas.pot_lo hg m c _)

lemma action_local {S : Set R3} (g m c : ℝ) (ψ : Sm) (i : Site a) (hS : tile i ⊆ S) :
    Measurable[MeasurableSpace.comap (observe S) inferInstance]
      (fun ζ => action g m c (ψ + ζ) i) := by
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe S) inferInstance
  have hm : Measurable (observe S) := Measurable.of_comap_le le_rfl
  let u (x : tile i) (ζ : Sm) := density g m c (ψ + ζ) x.val
  have h₁ : Measurable (Function.uncurry u) := by
    refine measurable_uncurry_of_continuous_of_measurable
      (fun ζ => (density_cont _ _ _ _).comp continuous_subtype_val) ?_
    intro x
    have he : Measurable (fun ζ => eval (ψ+ζ) x.val) :=
      ((measurable_pi_apply (⟨x.val,hS x.property⟩ : S)).comp hm).const_add (eval ψ x.val)
    exact ((((he.pow_const 4).sub ((he.pow_const 2).const_mul _)).add_const _).const_mul _).add
      (((he.pow_const 2).sub_const _).const_mul _)
  let μ : Measure (tile i) := Measure.comap Subtype.val (volume.restrict (cell a))
  have hcell : IsFiniteMeasure (volume.restrict (cell (a:ℝ))) :=
    (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).mp
      (cell_integrable continuous_const a)
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have h₂ : Measurable (fun ζ => ∫ x : tile i, u x ζ ∂μ) :=
    ((h₁.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have he (ζ) : action g m c (ψ + ζ) i = ∫ x : tile i, u x ζ ∂μ := by
    unfold action u μ
    rw [integral_subtype_comap (tile_meas i) (density g m c (ψ + ζ)),
      Measure.restrict_restrict (tile_meas i),Set.inter_comm]
  simp_rw [he]
  exact h₂

theorem bare_local [NeZero a] [NeZero L] (ho : Odd L) (g m c : ℝ) (ψ : Sm)
    (i : Site (a*L)) :
    (fun ζ => bare g m c (ψ + ζ) i) ∈ localRing L {parent a L i} :=
  (Complex.continuous_ofReal.measurable.comp
    (action_local g m c ψ i (tile_region ho i)).neg.exp).exists_eq_measurable_comp

end
end ConformalPhi4.Volume
