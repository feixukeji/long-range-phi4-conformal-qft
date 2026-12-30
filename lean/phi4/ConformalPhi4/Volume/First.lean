import ConformalPhi4.Volume.Bare
import ConformalPhi4.Volume.Iteration

/-! The first torus step from the actual bare action, with arbitrary fixed
extraction. For a single bare mark, only the marked factor needs L¹. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Extraction Polymer Classical

variable {a L : ℕ} {D : DCutoff} {Δ g m : ℝ} {γ : Measure Sm}

lemma local_meas {X : Finset (Site a)} {f : Sm → ℂ} (h : f ∈ localRing L X) :
    Measurable f := by
  obtain ⟨F,hm,rfl⟩ := h
  exact hm.comp (measurable_observe _)

lemma finite_product {ι : Type*} (A : Finset ι) (k : ι → Sm → ℂ)
    (h : ∀ i ∈ A, MemLp (k i) ∞ γ) : MemLp (∏ i ∈ A, k i) ∞ γ := by
  simpa using (MemLp.prod (p := fun _ => ∞) h)

variable [NeZero a] [NeZero L]
namespace Slice

local instance (priority := high) siteEq' (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

/-- The two Wick variances are evaluated on the full and the remaining band. -/
def initial (a L : ℕ) (D : DCutoff) (Δ g m : ℝ) (ψ : Sm)
    (F₀ F₁ : Finset (Site a) → Site a → ℂ) : Slice a L :=
  let c := D.P Δ 0 1 0
  let ct := (L:ℝ)^(-(2*Δ)) * c
  let v := bare (a := a*L) g m ct ψ
  ⟨v,fun i ζ => bare g m c (ψ+ζ) i - v i,F₀,F₁⟩

variable {ψ : Sm} {F₀ F₁ : Finset (Site a) → Site a → ℂ}


omit [NeZero a] [NeZero L] in
lemma initial_fine (i : Site (a*L)) (ζ : Sm) :
    (initial a L D Δ g m ψ F₀ F₁).fine i ζ = bare g m (D.P Δ 0 1 0) (ψ+ζ) i := by
  change (initial a L D Δ g m ψ F₀ F₁).v i + (bare g m (D.P Δ 0 1 0) (ψ+ζ) i - (initial a L D Δ g m ψ F₀ F₁).v i) = _
  rw [add_sub_cancel]

lemma initial_Z (ζ : Sm) :
    Z (initial a L D Δ g m ψ F₀ F₁).fine 0 ζ = (Real.exp (-D.V Δ g m (↑(a*L) : ℝ) (ψ+ζ)) : ℂ) := by
  rw [Z,gas_empty_activity,Finset.prod_apply]
  simp_rw [initial_fine]
  exact (show Z (bare (a := a*L) g m (D.P Δ 0 1 0) (ψ+ζ)) 0 =
    ∏ i, bare g m (D.P Δ 0 1 0) (ψ+ζ) (i : Site (a*L)) by rw [Z,gas_empty_activity]).symm.trans
      (bare_Z D Δ g m (ψ+ζ))

lemma initial_local (ho : Odd L) (i : Site (a*L)) :
    (initial a L D Δ g m ψ F₀ F₁).p i ∈ localRing L {parent a L i} := by
  have hv : (fun _ : Sm => (initial a L D Δ g m ψ F₀ F₁).v i) ∈ localRing L {parent a L i} :=
    ⟨fun _ => (initial a L D Δ g m ψ F₀ F₁).v i,measurable_const,rfl⟩
  exact (localRing L {parent a L i}).sub_mem (bare_local ho _ _ _ _ _) hv

lemma initial_bounded (ho : Odd L) (hg : 0 < g) (i : Site (a*L)) :
    MemLp ((initial a L D Δ g m ψ F₀ F₁).p i) ∞ γ := by
  obtain ⟨C,hC⟩ := bare_bound hg m (D.P Δ 0 1 0) i
  refine memLp_top_of_bound (local_meas (initial_local (D := D) (Δ := Δ) (g := g) (m := m) (ψ := ψ) (F₀ := F₀) (F₁ := F₁) ho i)).aestronglyMeasurable
    (C + ‖(initial a L D Δ g m ψ F₀ F₁).v i‖) (ae_of_all _ fun ζ => ?_)
  exact (norm_sub_le _ _).trans (add_le_add (hC (ψ+ζ)) le_rfl)

lemma initial_admissible [IsProbabilityMeasure γ] (ho : Odd L) (hg : 0 < g) :
    (initial a L D Δ g m ψ F₀ F₁).Admissible γ 0 := by
  refine ⟨fun X => Subring.zero_mem _,fun A _ U _ => ?_⟩
  have h : MemLp (∏ i ∈ U, (initial a L D Δ g m ψ F₀ F₁).p i) ∞ γ := finite_product _ _ (fun i _ => initial_bounded ho hg i)
  have h₀ : MemLp (∏ X ∈ A, (0 : Pol (a*L) (Sm → ℂ)) X) ∞ γ :=
    finite_product _ _ (fun X _ => memLp_top_const 0)
  exact (h.mul (r := ∞) h₀).integrable le_top

lemma initial_mark [IsProbabilityMeasure γ] (ho : Odd L) (hg : 0 < g)
    {k : Pol (a*L) (Sm → ℂ)} {x : Site (a*L)} (hk : At x k)
    (hm : ∀ X, k X ∈ localRing L (X.image (parent a L))) (hi : ∀ X, Integrable (k X) γ) :
    (initial a L D Δ g m ψ F₀ F₁).Admissible γ k := by
  refine ⟨hm,fun A hA U _ => ?_⟩
  have h : MemLp (∏ i ∈ U, (initial a L D Δ g m ψ F₀ F₁).p i) ∞ γ := finite_product _ _ (fun i _ => initial_bounded ho hg i)
  refine Integrable.mul_of_top_left ?_ h
  by_cases ha : ∀ X ∈ A, x ∈ X
  · rcases A.eq_empty_or_nonempty with rfl|⟨X,hX⟩
    · rw [prod_empty]; exact integrable_const _
    have he : A = {X} := eq_singleton_iff_unique_mem.mpr ⟨hX,fun Y hY =>
      Classical.byContradiction fun hn => (mem_fams.mp hA).2.2 Y hY X hX hn
        x (ha Y hY) x (ha X hX) (adj_refl _)⟩
    rw [he,prod_singleton]; exact hi X
  push Not at ha
  obtain ⟨X,hX,hn⟩ := ha
  rw [prod_eq_zero hX (hk X hn)]
  exact integrable_zero _ _ _

theorem first_step (ha : 3 ≤ a) (hL : 1 < L) (ho : Odd L) (hg : 0 < g)
    (law : ShellLaw D Δ a L γ) (m : ℝ) (ψ : Sm) (F₀ F₁ : Finset (Site a) → Site a → ℂ) :
    (∫ ζ, (Real.exp (-D.V Δ g m (↑(a*L) : ℝ) (ψ+ζ)) : ℂ) ∂γ) =
      (initial a L D Δ g m ψ F₀ F₁).total * Z (initial a L D Δ g m ψ F₀ F₁).coarse ((initial a L D Δ g m ψ F₀ F₁).output γ 0) := by
  have := law.1
  simp_rw [← initial_Z (F₀ := F₀) (F₁ := F₁)]
  exact step ha hL law (initial_local ho) (initial_admissible ho hg)

end Slice
end
end ConformalPhi4.Volume
