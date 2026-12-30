import ConformalQFT.RadialGapPairing

/-! Bochner integrals of the actual point vectors on separated supports. -/
namespace ConformalQFT.Radial
open MeasureTheory Filter Topology Set ConformalPhi4
open scoped InnerProductSpace ComplexConjugate
open Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {n m : ℕ} {x : Fin n → R3} {u : Fin n → Test} {v : Fin m → Test}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Δ : ℝ} {ν : Law} {S : Moments} {V : Tuple → H}

def interiorList (n : ℕ) : Set (Fin n → R3) :=
  {x | x ∈ Conf (Fin n) R3 ∧ ∀ i, ‖x i‖ ∈ Ioo (0:ℝ) 1}

lemma interior_open (n : ℕ) : IsOpen (interiorList n) := by
  have he : interiorList n = Conf (Fin n) R3 ∩ ⋂ i : Fin n, {x | ‖x i‖ ∈ Ioo (0:ℝ) 1} := by
    ext; simp [interiorList]
  rw [he]
  exact isOpen_conf.inter (isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (continuous_apply i).norm)

def box (u : Fin n → Test) := Set.univ.pi fun i => tsupport (u i)

def Nice (u : Fin n → Test) : Prop :=
  Compact u ∧ (∀ i, (0:R3) ∉ tsupport (u i)) ∧ box u ⊆ interiorList n

lemma weight_support (hx : weight u x ≠ 0) : x ∈ box u :=
  fun i _ => subset_tsupport (u i) (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i))

lemma Nice.valid (hu : Nice u) (hx : weight u x ≠ 0) : x ∈ interiorList n :=
  hu.2.2 (weight_support hx)

lemma Nice.product (hu : Nice u) : IsProdTest (Conf₀ (Fin n) R3) (fun i => ⇑(u i)) :=
  ⟨fun i => (u i).smooth _,hu.1,fun _ h =>
    ⟨(hu.2.2 h).1,fun i => norm_pos_iff.mp ((hu.2.2 h).2 i).1⟩⟩

def point (V : Tuple → H) (x : Fin n → R3) : H :=
  if h : x ∈ interiorList n then V ⟨n,x,h.1,h.2⟩ else 0

omit [InnerProductSpace ℂ H] in
lemma point_at (V : Tuple → H) (hx : x ∈ interiorList n) :
    point V x = V ⟨n,x,hx.1,hx.2⟩ := dif_pos hx

def appendJ (z : (Fin n → R3) × (Fin m → R3)) := Fin.append (J ∘ z.1) z.2

lemma appendJ_cont {y : Fin m → R3} (hx : x ∈ interiorList n) :
    ContinuousAt (appendJ (n := n) (m := m)) (x,y) := by
  have hj : ContinuousAt (fun z : (Fin n → R3) × (Fin m → R3) => J ∘ z.1) (x,y) :=
    continuousAt_pi.mpr (fun i => (continuousAt_J (norm_pos_iff.mp (hx.2 i).1)).comp
      (f := fun z : (Fin n → R3) × (Fin m → R3) => z.1 i)
      ((continuous_apply i).comp continuous_fst).continuousAt)
  exact (Fin.continuous_append n m).continuousAt.comp
    (f := fun z : (Fin n → R3) × (Fin m → R3) => (J ∘ z.1,z.2))
    (hj.prodMk_nhds continuous_snd.continuousAt)

lemma appendJ_conf {y : Fin m → R3} (hx : x ∈ interiorList n) (hy : y ∈ interiorList m) :
    appendJ (x,y) ∈ Conf (Fin (n+m)) R3 := by
  let X : Tuple := ⟨n,x,hx.1,hx.2⟩
  let Y : Tuple := ⟨m,y,hy.1,hy.2⟩
  simpa only [joined,one_smul,appendJ,X,Y] using joined_conf X Y (r := 1) ⟨one_pos,le_rfl⟩

lemma gram_continuous (hs : HasPointwiseCorrelations ν S)
    (hv : ∀ x y, ⟪V x,V y⟫_ℂ = (kernel Δ S x y : ℂ))
    {y : Fin m → R3} (hx : x ∈ interiorList n) (hy : y ∈ interiorList m) :
    ContinuousAt (fun z : (Fin n → R3) × (Fin m → R3) => ⟪point V z.1,point V z.2⟫_ℂ) (x,y) := by
  let a := fun z : Fin n → R3 => ∏ i, ‖z i‖^(-2*Δ)
  have h₁ : ContinuousAt (fun z : (Fin n → R3) × (Fin m → R3) => a z.1) (x,y) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have hi : ContinuousAt (fun z : (Fin n → R3) × (Fin m → R3) => ‖z.1 i‖) (x,y) :=
      ((continuous_apply i).comp continuous_fst).norm.continuousAt
    exact hi.rpow_const (Or.inl (hx.2 i).1.ne')
  have h₂ : ContinuousAt (fun z => S (n+m) (appendJ z)) (x,y) :=
    ((hs.cont _).continuousAt (isOpen_conf.mem_nhds (appendJ_conf hx hy))).comp
      (f := appendJ) (appendJ_cont hx)
  have hc : ContinuousAt (fun z => (↑(a z.1 * S (n+m) (appendJ z)) : ℂ)) (x,y) :=
    Complex.continuous_ofReal.continuousAt.comp (h₁.mul h₂)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [((interior_open n).prod (interior_open m)).mem_nhds
    (show (x,y) ∈ interiorList n ×ˢ interiorList m from ⟨hx,hy⟩)] with z hz
  rw [point_at V hz.1,point_at V hz.2,hv]
  rfl

lemma point_continuous (hs : HasPointwiseCorrelations ν S)
    (hv : ∀ x y, ⟪V x,V y⟫_ℂ = (kernel Δ S x y : ℂ)) (hx : x ∈ interiorList n) :
    ContinuousAt (fun z : Fin n → R3 => point V z) x := by
  have hc := gram_continuous hs hv hx hx
  have ha : ContinuousAt (fun y : Fin n → R3 => ⟪point V y,point V y⟫_ℂ) x :=
    hc.comp (f := fun y => (y,y)) (continuousAt_id.prodMk_nhds continuousAt_id)
  have hb : ContinuousAt (fun y : Fin n → R3 => ⟪point V y,point V x⟫_ℂ) x :=
    hc.comp (f := fun y => (y,x)) (continuousAt_id.prodMk_nhds continuousAt_const)
  have h : ContinuousAt (fun y : Fin n → R3 => ‖point V y - point V x‖^2) x := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact ((Complex.continuous_re.continuousAt.comp ha).sub
      (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hb))).add continuousAt_const
  have ht := h.sqrt.tendsto
  simp only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,Real.sqrt_zero] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr ht

def weighted (V : Tuple → H) (u : Fin n → Test) (x : Fin n → R3) :=
  (weight u x : ℂ) • point V x

def wave (V : Tuple → H) (u : Fin n → Test) : H := by
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  exact ∫ x, weighted V u x

variable [CompleteSpace H] {D : ℝ → H →L[ℂ] H}
    {R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H} {F : H ≃ₗᵢ[ℂ] H}
namespace Realizes
variable (h : Realizes Δ S V D R F)
include h

lemma weighted_int (hs : HasPointwiseCorrelations ν S) (hu : Nice u) :
    Integrable (weighted V u) := by
  have hc : IsCompact (box u) := isCompact_univ_pi fun i => (hu.1 i).isCompact
  have ht : ContinuousOn (weighted V u) (box u) :=
    (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ =>
      (u i).continuous.comp (continuous_apply i))).continuousOn.smul
      (fun _ hx => (point_continuous hs h.2.1 (hu.2.2 hx)).continuousWithinAt)
  exact (ht.integrableOn_compact hc).integrable_of_forall_notMem_eq_zero fun x hx => by
    simp [weighted,show weight u x = 0 from by_contra fun e => hx (weight_support e)]

lemma vacuum_wave (hs : HasPointwiseCorrelations ν S) (hu : Nice u) :
    ⟪V empty,wave V u⟫_ℂ = ((∫ φ, poly u φ ∂ν : ℝ) : ℂ) := by
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  unfold poly
  rw [wave,← integral_inner (h.weighted_int hs hu),hs.moment,← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪V empty, weighted V u x⟫_ℂ = ↑(weight u x * S n x)
  by_cases hx : weight u x = 0
  · simp [weighted,hx]
  rw [weighted,inner_smul_right,point_at V (hu.valid hx),h.2.1,Complex.ofReal_mul]
  have he : (∏ i, ‖empty.x i‖ ^ (-2*Δ)) = 1 := Finset.prod_eq_one fun i _ => Fin.elim0 i
  have hcast {l j : ℕ} (e : l = j) (z : Fin j → R3) : S l (z ∘ Fin.cast e) = S j z := by
    subst l; rfl
  rw [kernel,he,one_mul,Fin.append_left_nil _ _ (show empty.n = 0 from rfl),hcast]

end Realizes
end
end ConformalQFT.Radial
