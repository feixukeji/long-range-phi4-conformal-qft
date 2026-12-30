import ConformalQFT.MeshCov

/-! Mixed directional derivatives of locally finite interpolated kernels.
No regularity or decay of the lattice kernel is needed for the finite sum. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Filter
open scoped SchwartzMap ContDiff FourierTransform

noncomputable def diff (m : ℕ) (a : Fin m → R3) (f : R3 → ℝ) (x : R3) :=
  iteratedFDeriv ℝ m f x a

noncomputable def mixed (m n : ℕ) (a : Fin m → R3) (b : Fin n → R3)
    (c : R3 → R3 → ℝ) (x y : R3) := diff m a (fun t => diff n b (c t) y) x

lemma diff_congr {m : ℕ} (a : Fin m → R3) {f g : R3 → ℝ} {x : R3}
    (h : f =ᶠ[nhds x] g) : diff m a f x = diff m a g x := by
  rw [diff, diff, (h.iteratedFDeriv ℝ m).self_of_nhds]

lemma mixed_congr {m n : ℕ} (a : Fin m → R3) (b : Fin n → R3)
    {c c' : R3 → R3 → ℝ} {x y : R3}
    (h : ∀ᶠ u in nhds x, ∀ᶠ v in nhds y, c u v = c' u v) :
    mixed m n a b c x y = mixed m n a b c' x y :=
  diff_congr a (h.mono fun _ hu => diff_congr b hu)

lemma mixed_eq_zero_of_eventually {m n : ℕ} (a : Fin m → R3) (b : Fin n → R3)
    {c : R3 → R3 → ℝ} {x y : R3}
    (h : ∀ᶠ u in nhds x, ∀ᶠ v in nhds y, c u v = 0) : mixed m n a b c x y = 0 := by
  rw [mixed_congr a b (c' := fun _ _ => 0) h]
  simp [mixed, diff]

lemma mixed_eq_zero_of_nhds {m n : ℕ} (a : Fin m → R3) (b : Fin n → R3)
    {c : R3 → R3 → ℝ} {x y : R3}
    (h : ∀ᶠ q in nhds (x,y), c q.1 q.2 = 0) : mixed m n a b c x y = 0 :=
  mixed_eq_zero_of_eventually a b h.curry_nhds

lemma mixed_liftCov_range {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {d : ℝ} (hd : 0 < d) {c : Site → ℝ} {R : ℝ} (hr : ∀ z, R < ‖d • embed z‖ → c z = 0)
    {m n : ℕ} (a : Fin m → R3) (b : Fin n → R3) {x y : R3} (hxy : R + 40*d < ‖x-y‖) :
    mixed m n a b (liftCov K d c) x y = 0 := by
  have ht : Continuous (fun q : R3 × R3 => ‖q.1-q.2‖) := by fun_prop
  refine mixed_eq_zero_of_nhds a b ?_
  filter_upwards [(ht.tendsto (x,y)).eventually (lt_mem_nhds hxy)] with q hq
  exact liftCov_range hs hd hr _ _ hq

/-- This also applies to complex weights, using the real derivative and scalar action. -/
lemma iteratedFDeriv_coeff_sum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : 𝓢(ℝ,ℝ)) (d : ℝ) (E : Finset Site) (w : Site → G)
    {m : ℕ} (a : Fin m → R3) (x : R3) :
    iteratedFDeriv ℝ m (fun t => ∑ z ∈ E, coeff K d t z • w z) x a =
      ∑ z ∈ E, diff m a (fun t => coeff K d t z) x • w z := by
  have hf (z : Site) : ContDiffAt ℝ m (fun t => coeff K d t z) x :=
    (contDiff_infty.mp (coeff_smooth K d z) m).contDiffAt
  rw [iteratedFDeriv_fun_sum_apply (f := fun z t => coeff K d t z • w z)
    (fun z _ => (hf z).smul contDiffAt_const), sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [iteratedFDeriv_smul_const_apply (hf z)]
  rfl

lemma diff_coeff_sum (K : 𝓢(ℝ,ℝ)) (d : ℝ) (E : Finset Site) (w : Site → ℝ)
    {m : ℕ} (a : Fin m → R3) (x : R3) :
    diff m a (fun t => ∑ z ∈ E, coeff K d t z * w z) x =
      ∑ z ∈ E, diff m a (fun t => coeff K d t z) x * w z :=
  iteratedFDeriv_coeff_sum K d E w a x

/-- The two local stencils may be chosen independently, and work for
all orders, all directions, and every lattice covariance `c`. -/
lemma mixed_liftCov_sum {K : 𝓢(ℝ,ℝ)} {d : ℝ} {x y : R3} {E D : Finset Site}
    (hx : ∀ᶠ u in nhds x, ∀ z ∉ E, coeff K d u z = 0)
    (hy : ∀ᶠ v in nhds y, ∀ w ∉ D, coeff K d v w = 0)
    (c : Site → ℝ) {m n : ℕ} (a : Fin m → R3) (b : Fin n → R3) :
    mixed m n a b (liftCov K d c) x y =
      ∑ z ∈ E, ∑ w ∈ D, diff m a (fun u => coeff K d u z) x *
        diff n b (fun v => coeff K d v w) y * c (z-w) := by
  let B (w : Site) := diff n b (fun v => coeff K d v w) y
  let h (z : Site) := ∑ w ∈ D, B w * c (z-w)
  have he : (fun u => diff n b (liftCov K d c u) y) =ᶠ[nhds x]
      fun u => ∑ z ∈ E, coeff K d u z * h z := by
    filter_upwards [hx] with u hu
    let f (w : Site) := ∑ z ∈ E, coeff K d u z * c (z-w)
    have hg : liftCov K d c u =ᶠ[nhds y] fun v => ∑ w ∈ D, coeff K d v w * f w := by
      filter_upwards [hy] with v hv
      rw [liftCov_sum hu hv, Finset.sum_comm]
      simp only [f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [diff_congr b hg, diff_coeff_sum]
    simp only [h, B, f, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [mixed, diff_congr a he, diff_coeff_sum]
  simp only [h, B, Finset.mul_sum, mul_assoc]

lemma mixed_liftCov_finite {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (d : ℝ) (x y : R3) :
    ∃ E D : Finset Site, ∀ c : Site → ℝ, ∀ m n : ℕ, ∀ a : Fin m → R3, ∀ b : Fin n → R3,
      mixed m n a b (liftCov K d c) x y =
        ∑ z ∈ E, ∑ w ∈ D, diff m a (fun u => coeff K d u z) x *
          diff n b (fun v => coeff K d v w) y * c (z-w) := by
  obtain ⟨E, hx⟩ := coeff_local hs d x
  obtain ⟨D, hy⟩ := coeff_local hs d y
  exact ⟨E, D, fun c _ _ a b => mixed_liftCov_sum hx hy c a b⟩

end ConformalQFT.Lattice.Mesh
