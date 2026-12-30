import ConformalQFT.Griffiths

/-! Zero extension of the smaller replica. Its constant single-site contribution
on the complement is retained explicitly. -/

namespace ConformalQFT.Lattice.Griffiths

open MeasureTheory Set

noncomputable section

variable {E F : Finset Site}

def incl (hEF : E ⊆ F) (i : E) : F := ⟨i.val, hEF i.property⟩

def pad (E F : Finset Site) : Space E →ₗ[ℝ] Space F where
  toFun y i := replace E 0 y i.val
  map_add' y z := by
    ext i
    by_cases hi : i.val ∈ E <;> simp [replace, hi]
  map_smul' r y := by
    ext i
    by_cases hi : i.val ∈ E <;> simp [replace, hi]

def crop (hEF : E ⊆ F) : Space F →ₗ[ℝ] Space E where
  toFun t i := t (incl hEF i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pad_incl (hEF : E ⊆ F) (y : Space E) (i : E) : pad E F y (incl hEF i) = y i := by
  change replace E 0 y i.val = _
  simp [replace, i.property]

lemma pad_zero (y : Space E) (i : F) (hi : i.val ∉ E) : pad E F y i = 0 := by
  change replace E 0 y i.val = _
  simp [replace, hi]

lemma crop_pad (hEF : E ⊆ F) (y : Space E) : crop hEF (pad E F y) = y :=
  funext (pad_incl hEF y)

lemma pad_crop (hEF : E ⊆ F) (t : Space F) (ht : ∀ i : F, i.val ∉ E → t i = 0) :
    pad E F (crop hEF t) = t := by
  ext i
  by_cases hi : i.val ∈ E
  · exact pad_incl hEF (crop hEF t) ⟨i.val, hi⟩
  · rw [pad_zero _ _ hi, ht i hi]

lemma obs_pad (hEF : E ⊆ F) {n : ℕ} (x : Fin n → Site) (y : Space E) :
    obs F x (pad E F y) = obs E x y := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : x i ∈ F
  · rw [replace, dif_pos hi]
    rfl
  · have hn : x i ∉ E := fun h => hi (hEF h)
    simp [replace, hi, hn]

private lemma sum_pad (hEF : E ⊆ F) (f : F → ℝ) (hf : ∀ i : F, i.val ∉ E → f i = 0) :
    ∑ i : E, f (incl hEF i) = ∑ j : F, f j := by
  have hinj : Function.Injective (incl hEF) :=
    fun i j h => Subtype.ext (congrArg (fun k : F => k.val) h)
  refine Fintype.sum_of_injective _ hinj _ _ (fun i hi => hf i ?_) (fun _ => rfl)
  exact fun h => hi ⟨⟨i.val, h⟩, rfl⟩

def offset (s g m : ℝ) (E F : Finset Site) :=
  (∑ _ : E, B s g m) - ∑ _ : F, B s g m

lemma logW_pad (hEF : E ⊆ F) (s g m h : ℝ) (y : Space E) :
    logW s g m h y = logW s g m h (pad E F y) + offset s g m E F := by
  let row (i : F) := (∑ j : F, J s i j * pad E F y i * pad E F y j) +
    single s g m h (pad E F y i) - B s g m
  have hz (i : F) (hi : i.val ∉ E) : row i = 0 := by
    simp [row, pad_zero y i hi, single]
  have he (i : E) : row (incl hEF i) =
      (∑ j : E, J s i j * y i * y j) + single s g m h (y i) - B s g m := by
    unfold row
    rw [← sum_pad hEF (fun j => J s (incl hEF i) j * pad E F y (incl hEF i) * pad E F y j)
      (by intro j hj; rw [pad_zero _ _ hj, mul_zero])]
    simp only [pad_incl]
    rfl
  have heq := sum_pad hEF row hz
  simp_rw [he] at heq
  unfold row at heq
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at heq
  unfold logW offset
  linarith only [heq]

lemma logW_field (s g m h h' : ℝ) (t : Space F) :
    logW s g m h' t = logW s g m h t + ∑ i : F, (h'-h) * t i := by
  rw [logW, logW, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold single
  ring

/-- Use the same sign for both half-fields on `F \ E`. This guarantees that
the second replica remains zero there under the sign changes. -/
def linked (E F : Finset Site) : PairSigns F →* Signs F where
  toFun e i := if i.val ∈ E then e.2 i else e.1 i
  map_one' := by ext i; simp
  map_mul' e d := by ext i; by_cases hi : i.val ∈ E <;> simp [hi]

def link (E : Finset Site) (e : PairSigns F) : PairSigns F := (e.1, linked E F e)

abbrev Joint (F E : Finset Site) := Space F × Space E

def extendPair (E F : Finset Site) : Joint F E →ₗ[ℝ] PairSpace F :=
  (LinearMap.fst ℝ _ _).prod ((pad E F).comp (LinearMap.snd ℝ _ _))

def reducePair (hEF : E ⊆ F) : PairSpace F →ₗ[ℝ] Joint F E :=
  (LinearMap.fst ℝ _ _).prod ((crop hEF).comp (LinearMap.snd ℝ _ _))

def jointMix (hEF : E ⊆ F) (e : PairSigns F) : Joint F E →ₗ[ℝ] Joint F E :=
  (reducePair hEF).comp ((mix (link E e)).comp (extendPair E F))

lemma half_outside (t : Joint F E) (i : F) (hi : i.val ∉ E) :
    halfSum F (extendPair E F t) i = halfDiff F (extendPair E F t) i := by
  change (2:ℝ)⁻¹ * (t.1 i + pad E F t.2 i) = (2:ℝ)⁻¹ * (t.1 i - pad E F t.2 i)
  rw [pad_zero _ _ hi, add_zero, sub_zero]

lemma extend_mix (hEF : E ⊆ F) (e : PairSigns F) (t : Joint F E) :
    extendPair E F (jointMix hEF e t) = mix (link E e) (extendPair E F t) := by
  refine Prod.ext rfl (pad_crop hEF (mix (link E e) (extendPair E F t)).2 ?_)
  intro i hi
  change flip e.1 (halfSum F (extendPair E F t)) i -
    flip (linked E F e) (halfDiff F (extendPair E F t)) i = 0
  rw [flip_apply, flip_apply, half_outside t i hi]
  simp [coord, linked, hi]

lemma jointMix_twice (hEF : E ⊆ F) (e : PairSigns F) : Function.Involutive (jointMix hEF e) := by
  intro t
  change reducePair hEF (mix (link E e) (extendPair E F (jointMix hEF e t))) = t
  rw [extend_mix, mix_twice]
  exact Prod.ext rfl (crop_pad hEF t.2)

end
end ConformalQFT.Lattice.Griffiths
