import ConformalQFT.RadialGapCentral

/-! Centered monomials of low traces times the pre-extraction weight.
These are genuine real marks. A monomial not using a derivative in one
of the two distinguished coordinates is fixed by that reflection. -/

namespace ConformalQFT.Radial.Mark
open MeasureTheory Set Filter Topology ConformalPhi4
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics Dynamics.Frame FSp
open BMS.Projection BMS.Reality Classical
open scoped ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
    {σ n L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {y : Blk}

def word (σ : ℕ) (hσ : 2 ≤ σ) (y : Blk) (g m : ℂ) (c : ℝ) (a : Fin n → Spatial.Low) :
    RemainderData σ hσ :=
  fun X φ => if hy : y ∈ X then if X = {y} then
    (∏ j, (fieldTrace φ ⟨y,hy⟩ (a j) 0 : ℂ)) * Complex.exp (-potential Set.univ g m c φ)
  else 0 else 0

lemma word_off (g m : ℂ) (c : ℝ) (a : Fin n → Spatial.Low) (hne : X ≠ {y}) :
    word σ hσ y g m c a X = fun _ => 0 := by
  funext φ
  simp [word, hne]

lemma word_layer (ho : Odd L) (g m : ℂ) (c : ℝ) (a : Fin n → Spatial.Low) :
    toFineLayer L (word σ hσ (up (L := L) Δ₀) g m c a) = word σ hσ Δ₀ g m c a := by
  rw [origin_parent ho, rename_apply]
  funext X φ
  by_cases hx : X = {Δ₀}
  · subst X
    have hp := Wick.single_poly L (y := Δ₀) (i := 0) rfl
    have he : ({Δ₀} : Finset Blk).image (blockAtLayer 1) = {blockAtLayer 1 Δ₀} :=
      Finset.image_singleton ..
    have hy : blockAtLayer 1 Δ₀ ∈ ({Δ₀} : Finset Blk).image (blockAtLayer 1) :=
      Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
    rw [relabelRemainder, dif_pos hp, word, word, dif_pos hy, if_pos he,
      dif_pos (Finset.mem_singleton_self _), if_pos rfl, layer_potential]
    refine congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
    exact congrArg Complex.ofReal (layerFieldEquiv_trace hp.2 1 φ ⟨_,hy⟩ (a j) origin_cube)
  · rw [word_off _ _ _ _ hx, relabelRemainder]
    split_ifs with hp
    · have hn : X.image (blockAtLayer 1) ≠ {blockAtLayer 1 Δ₀} := by
        intro h
        apply hx
        rw [← image_blockAtLayer_image hp.2 1, h, Finset.image_singleton]
        rfl
      rw [word_off _ _ _ _ hn]
    · rfl

lemma trace_fixed {i : Fin 3} (x : X) (hx : x.val = Δ₀)
    (y : Mirror.mirror i X) (hy : y.val = Δ₀)
    {φ : BMS.Field σ hσ X} {ψ : BMS.Field σ hσ (Mirror.mirror i X)}
    (h : Mirror.Rel i φ ψ) (a : Spatial.Low) (ha : a.val i = 0) :
    fieldTrace ψ y a 0 = fieldTrace φ x a 0 := by
  have hm : y.val = reflectBlock i x.val := by rw [hx, hy, Mirror.reflect_origin]
  have he := h.trace x y hm a
  rw [← restrict_cubeInterior] at he
  have hs (l : Blk) := (cubeInterior_subset_cb l).trans cb_sub_cube
  have hc : Continuous (reflectE i) := by
    refine continuous_pi fun j => ?_
    simp only [reflectE_apply]
    split <;> fun_prop
  have ht : MapsTo (reflectE i) (cubeInterior y.val) (cubeInterior x.val) := by
    rw [mapsTo_iff_subset_preimage, Mirror.interior, hm]
  have hz : (0 : Flow.E3) ∈ cubeInterior y.val := by
    rw [hy]
    intro j _
    norm_num [Δ₀]
  have heq := Measure.eqOn_open_of_ae_eq he (cubeInterior_open y.val)
    (((fieldHasTraces ψ).1 y a).1.mono (hs _))
    (continuousOn_const.mul ((((fieldHasTraces φ).1 x a).1.mono (hs _)).comp hc.continuousOn ht))
  simpa only [ha, pow_zero, one_mul, show reflectE i 0 = 0 by ext j; simp] using heq hz

lemma word_symmetric (i : Fin 3) (a : Fin n → Spatial.Low) (ha : ∀ j, (a j).val i = 0)
    (g m : ℂ) (c : ℝ) : Mirror.Symmetric i (word σ hσ Δ₀ g m c a) := by
  intro X φ ψ h
  have he : Mirror.mirror i {Δ₀} = {Δ₀} := by
    rw [Mirror.mirror, Finset.image_singleton, Mirror.reflect_origin]
  by_cases hx : X = {Δ₀}
  · subst X
    have hy : Δ₀ ∈ Mirror.mirror i {Δ₀} := by rw [he]; simp
    rw [word, word, dif_pos hy, if_pos he, dif_pos (Finset.mem_singleton_self _), if_pos rfl,
      h.match_potential rfl]
    refine congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
    exact congrArg Complex.ofReal (trace_fixed ⟨_, Finset.mem_singleton_self _⟩ rfl
      ⟨_,hy⟩ rfl h (a j) (ha j))
  have hy : Mirror.mirror i X ≠ {Δ₀} := fun h => hx (Mirror.injX i (h.trans he.symm))
  rw [word_off _ _ _ _ hy, word_off _ _ _ _ hx]

def atom (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (a : Fin n → Spatial.Low) : Data A :=
  word _ _ Δ₀ (A.preG g m k) (A.preM g m k) ((A.J.D.C : Flow.E3 → ℝ) 0) a

theorem atom_real (F : Dynamics.Frame A g m C B) (k : ℕ) (a : Fin n → Spatial.Low) (hn : Even n) :
    ∃ v : A.RealV, v.val.val = atom A g m k a ∧ Parity A 1 v.val.val := by
  let X : Finset Blk := {Δ₀}
  have hx : IsPoly P.L 0 X := Wick.single_poly P.L rfl
  let t := A.trace_bound hx.2
  let z : ↥(cube Δ₀.pos) := ⟨0,origin_cube⟩
  let l (i : Fin n) := Limit.pointLinear t (Wick.anchor Δ₀) (a i) z
  let u := fun φ => ∏ i, l i φ
  let V := potential (hσ := A.S.rg.hσ) (X := X) Set.univ (A.preG g m k) (A.preM g m k)
    ((A.J.D.C : Flow.E3 → ℝ) 0)
  let w := fun φ => u φ * Complex.exp (-V φ)
  have hu (i) : Regular (fun φ => l i φ) :=
    Regular.of_comp (f := id) (l i) (Limit.pointLinear_bound _ _ _ _) contDiff_id
  have hu' : Regular u := Regular.prod Finset.univ (fun i _ => hu i)
  have hw : Regular (fun φ => Complex.exp (-V φ)) :=
    (t.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hreal := A.input_real g m k
  have hg : conj (A.preG g m k) = A.preG g m k := by
    rw [preG, map_mul, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr hreal.1]
  have hm : conj (A.preM g m k) = A.preM g m k := by
    rw [preM, map_mul, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr hreal.2.1]
  have hr (φ) : conj (w φ) = w φ := by
    unfold w u V
    rw [map_mul, map_prod, ← Complex.exp_conj, map_neg, potential_real hg hm]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => Complex.conj_ofReal _)
  have hp (φ) : w (-φ) = 1 * w φ := by
    simp only [w, u, V, map_neg, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
      hn.neg_one_pow, one_mul, BMS.potential_neg MeasurableSet.univ]
  have hh := Limit.h_positive A
  have hcost : fieldNorm A.S.rg.h P.κ w ≤ ENNReal.ofReal (Limit.allMonoCost A X n) := by
    refine fieldNorm_le_of_jet fun φ => ?_
    have h₁ := (fieldJet_prod_le hh.le Finset.univ (fun i _ => hu i) φ).trans
      (Finset.prod_le_prod' (fun i _ => Limit.linear_jet (l i)
        (Limit.pointLinear_bound _ _ _ _) hh.le φ))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow
      (add_nonneg (apply_nonneg _ _) hh.le)] at h₁
    refine (fieldJet_mul_le hu' hw hh.le φ).trans
      ((mul_le_mul h₁ (stableJet (F.critical.pre_stable F.ready (y := Δ₀) rfl k) φ)
        zero_le zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul (pow_nonneg (add_nonneg (apply_nonneg _ _) hh.le) _),
      ← ENNReal.ofReal_mul' (show 0 ≤ largeReg P.κ φ from (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (Limit.absorb_all A hx φ)
  have hfin := ne_top_of_le_ne_top (by unfold polymerWeight; finiteness)
    ((pin_cost (A := A) w).trans (mul_le_mul_of_nonneg_left hcost zero_le))
  obtain ⟨v, hv, hpar, _⟩ := pin_vector (A := A) hx (Finset.mem_singleton_self Δ₀) w
    (hu'.mul hw) hr hp ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hfin).symm.le F.small
  refine ⟨v, hv.trans ?_, hpar⟩
  refine data_eq_single (X := X) (fun φ => ?_) (fun _ he => pin_off _ he)
    (fun _ he => word_off _ _ _ _ he)
  rw [pin_self, atom, word, dif_pos (Finset.mem_singleton_self _), if_pos (show X = {Δ₀} from rfl)]
  rfl

end
end ConformalQFT.Radial.Mark
