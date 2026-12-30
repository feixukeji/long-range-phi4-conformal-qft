import ConformalQFT.GriffithsFlips

/-! Ginibre's two-copy comparison. The signs of the half-sum and half-difference
can be changed independently, by linear involutions on the original pair. -/

namespace ConformalQFT.Lattice.Griffiths

open MeasureTheory

noncomputable section

variable {E : Finset Site} {s g m m' h : ℝ} {n : ℕ}

section CharacterSums

variable {G : Type} [CommGroup G] [Fintype G] {a : G}

/-- The mixed quartic term only involves the squares. The remaining mixed
term has coefficient `2 * (m' - m)` and is ferromagnetic. -/
private lemma good_single_pair (s g : ℝ) (hm : m ≤ m') (hh : 0 ≤ h)
    (u v : G → ℝ) (hu : Good a u) (hv : Good a v)
    (hu₂ : ∀ e, (u e)^2 = (u a)^2) (hv₂ : ∀ e, (v e)^2 = (v a)^2) :
    Good a (fun e => Real.exp (single s g m h (u e + v e) + single s g m' h (u e - v e))) := by
  let even (r t : ℝ) := B s g m + B s g m' - (A s g m + A s g m') * (r + t) -
    2 * g * (r^2 + 6 * r * t + t^2)
  have he (x y : ℝ) :
      single s g m h (x+y) + single s g m' h (x-y) =
        (2*h*x + 2*(m'-m)*x*y) + even (x^2) (y^2) := by
    unfold single even A
    ring
  have h₁ := (Good.const (by positivity : 0 ≤ 2*h)).mul hu
  have h₂ := ((Good.const (by linarith : 0 ≤ 2*(m'-m))).mul hu).mul hv
  refine ((h₁.add h₂).exp.mul
    (Good.const (Real.exp_pos (even ((u a)^2) ((v a)^2))).le)).congr fun e => ?_
  rw [← Real.exp_add, he, hu₂ e, hv₂ e]

lemma good_weight_pair (hs : s ∈ Set.Ioo (0:ℝ) 1) (g : ℝ) (hm : m ≤ m') (hh : 0 ≤ h)
    (u v : G → Space E) (hu : ∀ i, Good a (fun e => u e i)) (hv : ∀ i, Good a (fun e => v e i))
    (hu₂ : ∀ i e, (u e i)^2 = (u a i)^2) (hv₂ : ∀ i e, (v e i)^2 = (v a i)^2) :
    Good a (fun e => W s g m h (u e + v e) * W s g m' h (u e - v e)) := by
  let pair (i j : E) (e : G) := 2 * J s i j * (u e i * u e j + v e i * v e j)
  let site (i : E) (e : G) :=
    single s g m h (u e i + v e i) + single s g m' h (u e i - v e i)
  have he (e : G) : logW s g m h (u e + v e) + logW s g m' h (u e - v e) =
      ∑ i : E, ((∑ j : E, pair i j e) + site i e) := by
    rw [logW, logW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    refine congrArg (· + site i e) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, pair]
    ring
  simp only [W, ← Real.exp_add, he]
  refine Good.exp_sum Finset.univ (fun i e => (∑ j : E, pair i j e) + site i e) fun i => ?_
  simp only [Real.exp_add]
  refine Good.mul (Good.exp (Good.sum Finset.univ (pair i) ?_))
    (good_single_pair s g hm hh _ _ (hu i) (hv i) (hu₂ i) (hv₂ i))
  intro j
  exact (Good.const (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (J_nonneg hs i j))).mul
    (((hu i).mul (hu j)).add ((hv i).mul (hv j)))

lemma good_obs_diff (u v : G → Space E) (hu : ∀ i, Good a (fun e => u e i))
    (hv : ∀ i, Good a (fun e => v e i)) (x : Fin n → Site) :
    Good a (fun e => obs E x (u e + v e) - obs E x (u e - v e)) := by
  refine (good_pair_products (a := a) Finset.univ
    (fun i e => replace E 0 (u e + v e) (x i))
    (fun i e => replace E 0 (u e - v e) (x i)) ?_ ?_).2
  · intro i
    by_cases hi : x i ∈ E
    · simp only [replace, dif_pos hi, Pi.add_apply, Pi.sub_apply]
      exact ((hu ⟨x i, hi⟩).add (hu ⟨x i, hi⟩)).congr fun e => by ring
    · simp only [replace, dif_neg hi, Pi.zero_apply, add_zero]
      exact Good.const le_rfl
  · intro i
    by_cases hi : x i ∈ E
    · simp only [replace, dif_pos hi, Pi.add_apply, Pi.sub_apply]
      exact ((hv ⟨x i, hi⟩).add (hv ⟨x i, hi⟩)).congr fun e => by ring
    · simp only [replace, dif_neg hi, Pi.zero_apply, sub_zero]
      exact Good.const le_rfl

end CharacterSums

abbrev PairSpace (E : Finset Site) := Space E × Space E
abbrev PairSigns (E : Finset Site) := Signs E × Signs E

def halfSum (E : Finset Site) : PairSpace E →ₗ[ℝ] Space E :=
  (2:ℝ)⁻¹ • (LinearMap.fst ℝ _ _ + LinearMap.snd ℝ _ _)

def halfDiff (E : Finset Site) : PairSpace E →ₗ[ℝ] Space E :=
  (2:ℝ)⁻¹ • (LinearMap.fst ℝ _ _ - LinearMap.snd ℝ _ _)

def mix (e : PairSigns E) : PairSpace E →ₗ[ℝ] PairSpace E :=
  let u := (flip e.1).comp (halfSum E)
  let v := (flip e.2).comp (halfDiff E)
  (u + v).prod (u - v)

lemma mix_twice (e : PairSigns E) : Function.Involutive (mix e) := by
  intro t
  have hu : halfSum E (mix e t) = flip e.1 (halfSum E t) := by
    ext i
    change (2:ℝ)⁻¹ * ((flip e.1 (halfSum E t) i + flip e.2 (halfDiff E t) i) +
      (flip e.1 (halfSum E t) i - flip e.2 (halfDiff E t) i)) = _
    ring
  have hv : halfDiff E (mix e t) = flip e.2 (halfDiff E t) := by
    ext i
    change (2:ℝ)⁻¹ * ((flip e.1 (halfSum E t) i + flip e.2 (halfDiff E t) i) -
      (flip e.1 (halfSum E t) i - flip e.2 (halfDiff E t) i)) = _
    ring
  change (flip e.1 (halfSum E (mix e t)) + flip e.2 (halfDiff E (mix e t)),
    flip e.1 (halfSum E (mix e t)) - flip e.2 (halfDiff E (mix e t))) = t
  rw [hu, hv, flip_twice, flip_twice]
  ext i <;> simp [halfSum, halfDiff] <;> ring

def difference (s g m m' h : ℝ) (x : Fin n → Site) (t : PairSpace E) :=
  W s g m h t.1 * W s g m' h t.2 * (obs E x t.1 - obs E x t.2)

lemma good_difference (hs : s ∈ Set.Ioo (0:ℝ) 1) (g : ℝ) (hm : m ≤ m') (hh : 0 ≤ h)
    (x : Fin n → Site) (t : PairSpace E) :
    ∃ a, Good a (fun e => difference s g m m' h x (mix e t)) := by
  let a := (anchor (halfSum E t), anchor (halfDiff E t))
  let u (e : PairSigns E) := flip e.1 (halfSum E t)
  let v (e : PairSigns E) := flip e.2 (halfDiff E t)
  have hu (i : E) : Good a (fun e => u e i) :=
    good_flip_comp _ i a (MonoidHom.fst _ _) rfl
  have hv (i : E) : Good a (fun e => v e i) :=
    good_flip_comp _ i a (MonoidHom.snd _ _) rfl
  refine ⟨a, (good_weight_pair hs g hm hh u v hu hv ?_ ?_).mul (good_obs_diff u v hu hv x)⟩
  · intro i e
    simp only [u, flip_sq]
  · intro i e
    simp only [v, flip_sq]

end
end ConformalQFT.Lattice.Griffiths
