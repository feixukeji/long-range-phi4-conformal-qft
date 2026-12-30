import ConformalPhi4.Volume.EarlyMark

/-! A finite-support polymer insertion in the bare density. Only
level-zero subsets of S survive, even if S contains other layers. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm} [NeZero a] {S X : Finset Blk} {φ : Sm} {v : Family A} {y : Blk}
open Ins Polymer Extraction Cluster

omit [NeZero a] in
lemma potential_split (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (hx : Level X) (φ : Sm) :
    evalData A (Limit.potentialAt A g m n) X φ =
      ∑ x ∈ X, evalData A (Limit.potentialAt A g m n) {x} φ := by
  let p : CPar := ⟨30,0,A.S.rg.σ,0,0,le_rfl,le_rfl,le_rfl,le_rfl⟩
  have hv (Y) (hy : Level Y) := potential_restrictSmooth p (j := 0) P.odd
    A.S.rg.hσ hy φ (quartic A g m n) (massTerm A g m n) ((A.J.D.C:E3 → ℝ) 0)
  simp only [lv_zero,quartic_eq,massTerm_eq,Complex.ofReal_sum] at hv
  refine (hv X hx).trans (sum_congr rfl fun x h => ?_)
  have hh := hv {x} (by intro z hz; rw [mem_singleton.mp hz]; exact hx x h)
  rw [sum_singleton] at hh
  exact hh.symm

lemma bare_hole (A : D.Dynamics P ε) (g m : ℝ) (hp : φ ∈ periodicSet a)
    (hx : Level X) (hi : (project a X).card = X.card) :
    gOut Adj univ (siteWeight a A g m 0 φ) 0 (project a X) =
    Complex.exp (evalData A (Limit.potentialAt A g m 0) X φ) *
      Z (siteWeight a A g m 0 φ) 0 := by
  let V := siteWeight a A g m 0 φ
  have he : (∏ i ∈ project a X, V i) =
      Complex.exp (-evalData A (Limit.potentialAt A g m 0) X φ) := by
    rw [project,prod_image (card_image_iff.mp hi),potential_split A g m 0 hx,
      ← sum_neg_distrib,Complex.exp_sum]
    exact prod_congr rfl fun i _ => (lift_site A g m 0 hp i).symm
  have ho : outside Adj (project a X) (0 : Pol a ℂ) = 0 := by ext; simp [outside]
  rw [gOut_gas adj_refl,ho,gas_empty_activity,Z,gas_empty_activity]
  let : DecidableEq (Site a) := Classical.typeDecidableEq _
  change (∏ i ∈ univ \ project a X, V i) = _ * (∏ i, V i)
  erw [← prod_sdiff (f := V) (subset_univ (project a X)),he,Complex.exp_neg]
  have hne := Complex.exp_ne_zero (evalData A (Limit.potentialAt A g m 0) X φ)
  field_simp

omit [NeZero a] in
lemma initial_preimage (_hv : Input A P.κ {y} v)
    (hs : ∀ X, ¬ X ⊆ S → ∀ φ, values v X φ = 0)
    {a : ℕ} {Y : Finset (Site a)} (hY : initialMark a A (values v) y Y φ ≠ 0) :
    ∃ X ∈ S.powerset.filter Level, project a X = Y := by
  unfold initialMark at hY
  split at hY
  · rename_i h
    obtain ⟨hc,_,hf⟩ := h
    let Z := Y.image (block 0 ∘ hf.choose)
    have hz := hf.choose_spec.1.polymer hc P.odd.pos 0
    have ht : Z ⊆ S := by_contra fun hn => hY (hs Z hn _)
    exact ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr ht,hz.2⟩,hf.choose_spec.1.project_blocks 0⟩
  exact (hY rfl).elim

omit [NeZero a] in
lemma observable_level (A : D.Dynamics P ε) (g m : ℝ) (hv : Input A P.κ {y} v)
    (S : Finset Blk) (φ : Sm) :
    Limit.observable A g m S (values v) φ =
      ∑ X ∈ S.powerset.filter Level, evalData A (values v) X φ *
        Complex.exp (evalData A (Limit.potentialAt A g m 0) X φ) := by
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro X hX hn
  exact mul_eq_zero_of_left (hv.2.1.1 X
    (fun h => hn (mem_filter.mpr ⟨hX,h.2⟩)) _) _

variable [NeZero P.L]
omit [NeZero a] in
theorem bare_observable (g m : ℝ) (hv : Input A P.κ {y} v)
    (hs : ∀ X, ¬ X ⊆ S → ∀ φ, values v X φ = 0) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ ∈ periodicSet a,
      insertF A g m 0 (advanced A g m v y 0) a φ =
        Limit.observable A g m S (values v) φ * bulkF A g m 0 a φ := by
  let T := S.powerset.filter Level
  have hy : y ∈ ({y} : Finset Blk) := mem_singleton_self y
  have h : Agrees A (fun a _ => initialMark a A (values v) y) (values v) := by
    refine agrees_anchor (hv.1.2 y hy) ?_
    filter_upwards [eventually_ge_atTop 3] with a ha _ using initialMark_eq ha hv hy
  obtain ⟨r,hr⟩ := ((eventually_all_finset T).mpr
    (fun X hx => window_eventually (mem_filter.mp hx).2)).exists
  have ht := (eventually_all_finset T).mpr (fun X hx => h X (mem_filter.mp hx).2)
  filter_upwards [ht,eventually_ge_atTop (2*r+2)] with a h₁ ha _ φ hp
  have hi : Set.InjOn (project a) T := by
    intro X hx Y hy hxy
    have he := congrArg (image (block 0 ∘ unchart a r)) hxy
    rwa [chart_section ha (hr _ hx),chart_section ha (hr _ hy)] at he
  have hz : smearSource 0 φ = 0 := by simp [smearSource]
  have hK : atField (torusK A g m 0 a) φ = 0 := by rw [torusK_zero]; rfl
  rw [insertF,density₁,hz,Complex.ofReal_zero,Complex.exp_zero,one_mul,hK,
    observable_level _ _ _ hv,bulkF,density₀,hK,sum_mul]
  let w := initialMark a A (values v) y
  let V := siteWeight a A g m 0 φ
  change (∑ Y ∈ (univ : Finset (Site a)).powerset, w Y φ * gOut Adj univ V 0 Y) = _
  have hu : T.image (project a) ⊆ (univ : Finset (Site a)).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  refine (sum_subset (f := fun Y => w Y φ * gOut Adj univ V 0 Y) hu ?_).symm.trans ?_
  · intro Y _ hn
    exact mul_eq_zero_of_left (by_contra fun hY => hn (mem_image.mpr (initial_preimage hv hs hY))) _
  rw [sum_image hi]
  refine sum_congr rfl fun X hx => ?_
  unfold w V
  rw [h₁ X hx φ hp,bare_hole A g m hp (mem_filter.mp hx).2 (project_size ha (hr _ hx)),mul_assoc]

end
end ConformalPhi4.Volume
