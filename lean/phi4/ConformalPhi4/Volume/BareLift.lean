import ConformalPhi4.Volume.LiftMarks
import ConformalPhi4.Volume.Unfold

/-! Concrete local inputs for the first step. Even where the centred cell
cuts through blocks the lifted noise difference is BMS.localP. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS Tiling Classical

variable {a L σ : ℕ} {X : Finset (Site a)} {f : Site a → Grid} {ψ : Sm}
  {D : DCutoff} {g m Δ : ℝ}

lemma inside_child (ho : Odd L) {x : Site (a*L)} (hx : parent a L x ∈ X) {y : E3}
    (hy : y ∈ cb (lower L f x)) : DCutoff.euclid y ∈ liftedRegion L X f := by
  have hu : up (L := L) (lower L f x) = upper f (parent a L x) := by
    have : NeZero L := ⟨ho.pos.ne'⟩
    exact up_lower f x
  have ht := shrink_cube ho (lower L f x)
    (Set.mem_image_of_mem (fun z : E3 => (L:ℝ)⁻¹ • z) (cb_sub_cube hy))
  rw [hu] at ht
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  refine ⟨_,hx,fun i => ?_⟩
  have hb : |(L:ℝ)⁻¹ * y i - (f (parent a L x) i : ℝ)| ≤ 1/2 := mem_cube.mp ht i
  have hh := mul_le_mul_of_nonneg_left hb hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_inv_cancel_left₀ hp.ne'] at hh
  exact hh.trans_eq (by ring)

theorem block_measurable {S : Set R3} {l : Blk}
    (hs : ∀ y ∈ cb l, DCutoff.euclid y ∈ S) (hσ : 2 ≤ σ)
    (g m c : ℝ) (ψ : Sm) :
    Measurable[MeasurableSpace.comap (observe S) inferInstance] (fun ζ =>
      potential Set.univ g m c (restrictSmooth σ hσ {l} (ζ+ψ))) := by
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe S) inferInstance
  have hm : Measurable (observe S) := Measurable.of_comap_le le_rfl
  let μ : Measure (cb l) := Measure.comap Subtype.val volume
  have hμ : IsFiniteMeasure μ := by
    have hf : IsFiniteMeasure ((volume : Measure E3).restrict (cb l)) :=
      isFiniteMeasure_restrict.mpr (by rw [cb_vol]; simp)
    have he : μ = Measure.comap (Subtype.val : cb l → E3) (volume.restrict (cb l)) := by
      rw [(MeasurableEmbedding.subtype_coe (cb_meas l)).comap_restrict,
        show (Subtype.val : cb l → E3) ⁻¹' cb l = Set.univ from
          Set.eq_univ_of_forall fun x => x.property,Measure.restrict_univ]
    rw [he]; infer_instance
  let v (x : cb l) (ζ : Sm) := ((ζ+ψ : Sm) : E3 → ℝ) x.val
  have hu : Measurable (Function.uncurry v) := by
    refine measurable_uncurry_of_continuous_of_measurable
      (fun ζ => (sm_cont (ζ+ψ)).comp continuous_subtype_val) (fun x => ?_)
    exact ((measurable_pi_apply (⟨DCutoff.euclid x.val,hs _ x.property⟩ : S)).comp hm).add_const
      ((ψ : E3 → ℝ) x.val)
  let F (ζ : Sm) (x : E3) := g * wick4 c (((ζ+ψ : Sm) : E3 → ℝ) x) +
    m * wick2 c (((ζ+ψ : Sm) : E3 → ℝ) x)
  have hF : Measurable (fun p : Sm × cb l => F p.1 p.2.val) := by
    have h : Measurable (fun p : Sm × cb l => v p.2 p.1) := hu.comp measurable_swap
    exact ((((h.pow_const 4).sub ((h.pow_const 2).const_mul _)).add_const _).const_mul _).add
      (((h.pow_const 2).sub_const _).const_mul _)
  have hi : Measurable (fun ζ => ∫ x : cb l, F ζ x.val ∂μ) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have he (ζ : Sm) : potential Set.univ g m c (restrictSmooth σ hσ {l} (ζ+ψ)) =
      (↑(∫ x : cb l, F ζ x.val ∂μ : ℝ) : ℂ) := by
    rw [potential_block]
    exact congrArg Complex.ofReal (integral_subtype_comap (μ := volume) (cb_meas l) (F ζ)).symm
  simp_rw [he]
  exact hi.complex_ofReal

def ordinaryP (hσ : 2 ≤ σ) (g m c ct : ℝ) (ψ : Sm) (l : Blk) (ζ : Sm) :=
  localP g m c ct (restrictSmooth σ hσ {l} ζ) (restrictSmooth σ hσ {l} ψ)

theorem copy_p (ha : 0 < a) (ho : Odd L) (h : Lift X f)
    (hψ : ψ ∈ DCutoff.periodicSet ((a:ℝ)*L)) (hσ : 2 ≤ σ) (g m c ct : ℝ)
    (x : Site (a*L)) (hx : parent a L x ∈ X) :
    Copy L X f (fun ζ => bare g m c (ψ+ζ) x - bare g m ct ψ x)
      (ordinaryP hσ g m c ct ψ (lower L f x)) := by
  have : NeZero L := ⟨ho.pos.ne'⟩
  have : NeZero a := ⟨ha.ne'⟩
  have he : reduce (a*L) (lower L f x).pos = x :=
    child_section h (mem_child_chart.mpr hx)
  have hp : 0 < a*L := Nat.mul_pos ha ho.pos
  constructor
  · intro ζ hζ
    have hv : ψ+ζ ∈ DCutoff.periodicSet (↑(a*L):ℝ) := by
      rw [Nat.cast_mul]
      intro y z
      exact congrArg₂ (· + ·) (hψ y z) (hζ y z)
    have hψ' : ψ ∈ DCutoff.periodicSet (↑(a*L):ℝ) := by rwa [Nat.cast_mul]
    have hb := bare_potential hσ hp hv g m c (lower L f x)
    have ht := bare_potential hσ hp hψ' g m ct (lower L f x)
    rw [he,map_add,add_comm (restrictSmooth _ _ _ ψ)] at hb
    rw [he] at ht
    exact congrArg₂ (· - ·) hb ht
  · have hm := block_measurable (S := liftedRegion L X f) (l := lower L f x)
      (fun _ hy => inside_child ho hx hy) hσ g m c ψ
    simp only [map_add] at hm
    exact hm.neg.cexp.sub_const _


variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  [NeZero a] [NeZero P.L] {γ : Measure Sm}

theorem Lift.bareStep (h : Lift X f) (A : D.Dynamics P ε) (ha : 29 ≤ a)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (hψ : ψ ∈ DCutoff.periodicSet ((a:ℝ)*P.L))
    (g m : ℝ) (F₀ F₁ : Finset (Site a) → Site a → ℂ) :
    let d := scalingDimension ε
    let s := Slice.initial a P.L D d g m ψ F₀ F₁
    let c := D.P d 0 1 0
    let p := ordinaryP A.S.rg.hσ g m c ((P.L:ℝ)^(-(2*d))*c) ψ
    s.output γ 0 X =
      ({s with p := p ∘ lower P.L f} : Slice a P.L).onBlocks A.J.M.P 0 (X.image (upper f)) := by
  intro d s c p
  apply h.finiteStep A ha law
  · exact fun _ _ => ⟨fun _ _ => rfl,measurable_const⟩
  · exact fun i hi => copy_p (by omega) P.odd h hψ A.S.rg.hσ g m c _ i hi

end
end ConformalPhi4.Volume
