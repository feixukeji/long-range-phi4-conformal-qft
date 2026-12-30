import ConformalQFT.SpinMonotonePad

/-! Simultaneous comparison in the volume and the external field. -/

namespace ConformalQFT.Lattice.Griffiths

open MeasureTheory Set

noncomputable section

variable {E F : Finset Site} {s g m h h' : ℝ} {n : ℕ}

def jointDiff (s g m h h' : ℝ) (x : Fin n → Site) (t : Joint F E) :=
  W s g m h' t.1 * W s g m h t.2 * (obs F x t.1 - obs E x t.2)

lemma jointDiff_eq (hEF : E ⊆ F) (s g m h h' : ℝ) (x : Fin n → Site) (t : Joint F E) :
    jointDiff s g m h h' x t =
      Real.exp (offset s g m E F) * Real.exp (∑ i : F, (h'-h) * t.1 i) *
        difference s g m m h x (extendPair E F t) := by
  unfold jointDiff difference
  change W s g m h' t.1 * W s g m h t.2 * (obs F x t.1 - obs E x t.2) =
    _ * (W s g m h t.1 * W s g m h (pad E F t.2) * (obs F x t.1 - obs F x (pad E F t.2)))
  rw [obs_pad hEF]
  unfold W
  rw [logW_field s g m h h', logW_pad hEF s g m h t.2, Real.exp_add, Real.exp_add]
  ring

lemma good_jointDiff (hs : s ∈ Ioo (0:ℝ) 1) (hh : 0 ≤ h) (hle : h ≤ h')
    (hEF : E ⊆ F) (g m : ℝ) (x : Fin n → Site) (t : Joint F E) :
    ∃ a, Good a (fun e => jointDiff s g m h h' x (jointMix hEF e t)) := by
  let U := halfSum F (extendPair E F t)
  let V := halfDiff F (extendPair E F t)
  let a : PairSigns F := (anchor U, anchor V)
  let u (e : PairSigns F) := flip e.1 U
  let v (e : PairSigns F) := flip (linked E F e) V
  have ha : linked E F a = anchor V := by
    funext i
    by_cases hi : i.val ∈ E
    · simp [a, linked, hi]
    · have he : U i = V i := half_outside t i hi
      simp [a, linked, hi, anchor, he]
  have hu (i : F) : Good a (fun e => u e i) :=
    good_flip_comp U i a (MonoidHom.fst _ _) rfl
  have hv (i : F) : Good a (fun e => v e i) :=
    good_flip_comp V i a (linked E F) ha
  have hw : Good a (fun e => W s g m h (u e + v e) * W s g m h (u e - v e)) := by
    refine good_weight_pair hs g le_rfl hh u v hu hv ?_ ?_
    · intro i e
      simp only [u, flip_sq]
    · intro i e
      simp only [v, flip_sq]
  have ht : Good a (fun e => Real.exp (∑ i : F, (h'-h) * (u e i + v e i))) := by
    exact (Good.sum Finset.univ (fun i e => (h'-h) * (u e i + v e i)) fun i =>
      (Good.const (sub_nonneg.mpr hle)).mul ((hu i).add (hv i))).exp
  refine ⟨a, ?_⟩
  simp_rw [jointDiff_eq hEF, extend_mix]
  exact ((Good.const (Real.exp_pos (offset s g m E F)).le).mul ht).mul
    (hw.mul (good_obs_diff u v hu hv x))

lemma compare_boxes (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (hh : 0 ≤ h)
    (hle : h ≤ h') (hEF : E ⊆ F) (x : Fin n → Site) :
    moment s g m h E x * partition s g m h' F ≤ moment s g m h' F x * partition s g m h E := by
  let D (t : Space F) := W s g m h' t
  let H (t : Space E) := W s g m h t
  let P (t : Space F) := D t * obs F x t
  let Q (t : Space E) := H t * obs E x t
  have hD : Integrable D := weight_integrable hs hg m h' F
  have hH : Integrable H := weight_integrable hs hg m h E
  have hP : Integrable P := moment_integrable hs hg m h' F x
  have hQ : Integrable Q := moment_integrable hs hg m h E x
  have he (t : Joint F E) : jointDiff s g m h h' x t =
      P t.1 * H t.2 - D t.1 * Q t.2 := by
    unfold jointDiff P Q D H
    ring
  have hi : Integrable (jointDiff s g m h h' x (F := F) (E := E)) (volume.prod volume) := by
    rw [funext he]
    exact (hP.mul_prod hH).sub (hD.mul_prod hQ)
  have hhaar : Measure.IsAddHaarMeasure (volume.prod volume : Measure (Joint F E)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Space F)) (volume : Measure (Space E))
  have hp := integral_of_signs (jointMix hEF) (jointMix_twice hEF) hi
    (good_jointDiff hs hh hle hEF g m x)
  simp_rw [he] at hp
  rw [integral_sub (hP.mul_prod hH) (hD.mul_prod hQ), integral_prod_mul, integral_prod_mul,
    sub_nonneg, mul_comm (∫ t, D t)] at hp
  exact hp

end
end ConformalQFT.Lattice.Griffiths
