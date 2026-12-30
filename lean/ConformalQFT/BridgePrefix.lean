import ConformalQFT.BridgeBackground
import ConformalPhi4.Limit.ShiftedBand

/-! Composition of background steps, retaining the dependence on an
arbitrary external periodic field at the end of the band. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Cylinder CompactPath shrink down)
open DCutoff (periodicSet)
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6200
set_option Elab.async false
attribute [local irreducible] RG.Shell.step Volume.fibreLoss Dg
attribute [local instance high] siteEq

def bare (b m c : ℝ) : Cylinder :=
  fun a _ φ => ∏ i : Volume.Site a, Volume.bare b m c φ i

variable {a : ℕ} [NeZero a] {b m c : ℝ}

lemma bare_congr {l : ℕ} [NeZero l] (h : a = l) : bare b m c a = bare b m c l := by
  subst l; rfl

lemma bare_meas (a : ℕ) [NeZero a] (b m c : ℝ) : Measurable (bare b m c a) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  exact Volume.Sees.bare (u := id) (X := {i}) (fun x _ => Volume.eval_meas x) b m c
    (mem_singleton_self i)

lemma bare_bound (a : ℕ) [NeZero a] (hb : 0 < b) (m c : ℝ) :
    ∃ M, ∀ φ, ‖bare b m c a φ‖ ≤ M := by
  choose d hd using Volume.bare_bound (a := a) hb m c
  refine ⟨∏ i, d i,fun φ => ?_⟩
  rw [bare,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hd i φ

lemma bare_int (a : ℕ) [NeZero a] (hb : 0 < b) (m c : ℝ) (ψ : Sm)
    (γ : Measure Sm) [IsFiniteMeasure γ] :
    Integrable (fun ζ => bare b m c a (ψ+ζ)) γ := by
  obtain ⟨M,h⟩ := bare_bound a hb m c
  have hm : Measurable (fun ζ => bare b m c a (ψ+ζ)) :=
    (bare_meas a b m c).comp (measurable_const.add measurable_id)
  exact Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun _ => h _)

lemma compact_add {L n l : ℕ} {ε : ℝ} {C U V : Sm} (hl : 1 ≤ L)
    (h : CompactPath (bandOf L ε n C U)) (h' : CompactPath (bandOf L ε l U V)) :
    CompactPath (bandOf L ε (n+l) C V) := by
  let r := (L:ℝ)^n
  have hp : 0 < r := Mix.dilation_pos hl n
  have he : (bandOf L ε (n+l) C V : E3 → ℝ) =
      Mix.coarseBand r⁻¹ (dim ε) (bandOf L ε l U V) + (bandOf L ε n C U : E3 → ℝ) := by
    funext x
    simp only [Pi.add_apply,Mix.coarseBand,Real.inv_rpow hp.le,← Real.rpow_neg hp.le]
    exact Mix.telescope hl ε n l C U V (DCutoff.euclid x)
  rw [CompactPath,he]
  exact (Mix.coarse_compact (inv_pos.mpr hp) _ h').add h

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε : ℝ} (A : D.Dynamics P ε) (J : A.S.rg.Shell) {C U : Sm} {n : ℕ}
    {y : A.S.rg.Point} {K : Family}

lemma band_one : bandOf P.L ε 1 J.D.C J.D.Cp = J.D.Γ := by
  apply Subtype.ext
  funext x
  change (J.D.C:E3 → ℝ) x - ((P.L:ℝ)^1)^(-(2*dim ε)) *
    (J.D.Cp:E3 → ℝ) (((P.L:ℝ)^1)⁻¹ • x) = _
  rw [pow_one,show -(2*dim ε) = -(3-ε)/2 by unfold dim; ring,J.D.covariance_split]
  exact add_sub_cancel_right .. 

lemma shrink_end (n : ℕ) (φ : Sm) :
    shrink A (n+1) φ = shrink A n (down P.L ε φ) := by
  rw [Limit.shrink_add,Volume.shrink_succ,Volume.shrink_zero]

def BandLaw (L : ℕ) (ε : ℝ) (n : ℕ) (C U : Sm) (a : ℕ) (γ : Measure Sm) :=
  Periodic (bandOf L ε n C U) ((a:ℝ)*(L:ℝ)^n) γ

variable [NeZero P.L]

lemma append_law {γ : Measure Sm} (hc : CompactPath (bandOf P.L ε n C J.D.C))
    (hg : BandLaw P.L ε n C J.D.C (a*P.L) γ)
    (h : Periodic J.D.Γ ((a:ℝ)*P.L) (law A J a)) :
    BandLaw P.L ε (n+1) C J.D.Cp a (combine P.L ε n γ (law A J a)) := by
  have hp : 0 < (a:ℝ)*P.L := mul_pos (by exact_mod_cast NeZero.pos a) (zero_lt_one.trans P.L1)
  rw [BandLaw,Nat.cast_mul] at hg
  rw [BandLaw,pow_succ',← mul_assoc]
  rw [← band_one A J] at h
  exact Periodic.combine P.odd.pos ε hp hc (by rw [band_one A J]; exact compact_kernel _) hg h

def Prefix (b m : ℝ) (C : Sm) (n : ℕ) (y : A.S.rg.Point) (U : Sm) (K : Family) :=
  valid A y U K ∧ CompactPath (bandOf P.L ε n C U) ∧
    ∀ a : ℕ, ∀ [NeZero a], 29 ≤ a →
      ∃ (γ : Measure Sm) (z : ℂ), BandLaw P.L ε n C U a γ ∧ z ≠ 0 ∧
        ∀ φ ∈ periodicSet a,
          (∫ ζ, bare b m ((C:E3 → ℝ) 0) (a*P.L^n) (shrink A n φ+ζ) ∂γ) =
            z * gas A y ((U:E3 → ℝ) 0) (K a) φ

theorem prefix_zero (b m : ℝ) (C : Sm) :
    Prefix A b m C 0 (A.start b m) C (fun _ _ => 0) := by
  refine ⟨initial_valid A b m C,?_,?_⟩
  · have he : bandOf P.L ε 0 C C = 0 := by
      apply Subtype.ext
      funext x
      simpa [DCutoff.eval] using Mix.eval_band P.L 0 ε C C (DCutoff.euclid x)
    rw [he]; exact HasCompactSupport.zero
  intro a _ _
  refine ⟨Measure.dirac 0,1,Periodic.dirac _ _ _ _,one_ne_zero,fun φ _ => ?_⟩
  let _ := sm_singletons
  rw [integral_dirac,add_zero,Volume.shrink_zero,one_mul,gas,Volume.Z]
  change _ = Extraction.gasOn _ _ _ 0
  rw [Volume.gas_empty_activity]
  have he : A.S.rg.gbar+(A.start b m).1 = b := add_sub_cancel ..
  simp only [onSite,he]
  rw [bare_congr (show a*P.L^0 = a by simp)]
  rfl

theorem Prefix.append (hb : 0 < b) (hv : Available P ε) (room : Volume.Room A)
    (hy : A.S.rg.size y ≤ 1) (h : Prefix A b m C n y J.D.C K) :
    Prefix A b m C (n+1) (J.flow.f y) J.D.Cp (advance A J y K) := by
  refine ⟨advance_valid A J y hv room hy h.1,compact_add P.odd.pos h.2.1
    (by rw [band_one A J]; exact compact_kernel _),?_⟩
  intro a _ ha
  let μ := law A J a
  have hl := law_good A J hv (by omega : 3 ≤ a)
  have ha' := ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos)
  obtain ⟨γ,z,hγ,hz,he⟩ := h.2.2 (a*P.L) ha'
  have : IsProbabilityMeasure μ := hl.1.1
  have : IsProbabilityMeasure γ := hγ.1
  refine ⟨_,z*vac A J y a,append_law A J h.2.1 hγ hl.1,
    mul_ne_zero hz (vac_ne A J y),fun φ hp => ?_⟩
  let B := bare b m ((C:E3 → ℝ) 0) (a*P.L^(n+1))
  let F := fun ζ => B (shrink A (n+1) φ+ζ)
  have hm := Volume.blend_measurable P.L n (dim ε)
  have hi : Integrable F ((μ.prod γ).map (Volume.blend P.L n (dim ε))) := bare_int _ hb _ _ _ _
  have hi' : Integrable (fun p => F (Volume.blend P.L n (dim ε) p)) (μ.prod γ) :=
    hi.comp_measurable hm
  change (∫ ζ, F ζ ∂(μ.prod γ).map (Volume.blend P.L n (dim ε))) = _
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable,
    integral_prod _ hi',mul_assoc]
  have hs := (gas_step A J y hl ha hy (h.1 _ ha').1 hp).2
  unfold advance
  rw [← hs,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hl.1.2.2.2.2] with η hη
  rw [← Nat.cast_mul] at hη
  have he' := he _ (Volume.down_add_periodic hp hη ε)
  refine Eq.trans ?_ he'
  have heq : a*P.L^(n+1) = a*P.L*P.L^n := by rw [pow_succ',mul_assoc]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  change B (shrink A (n+1) φ+(shrink A n η+ζ)) = _
  rw [shrink_end,map_add,← add_assoc]
  unfold B
  rw [bare_congr heq]

end
end ConformalQFT.Lattice.Bridge
