import ConformalPhi4.InsEnd

/-! §9.6。挖洞前后对数之差，与同时交两个洞的连通项。 -/

open Finset Filter Topology
namespace ConformalPhi4.GasLog

open Cluster Polymer Jet Classical
noncomputable section

variable {ι : Type*} {T : ι → ι → Prop} {Λ : Finset ι} {D : ℕ}
  {a : Finset ι → ℝ → ℝ} {ζ : Finset ι → ℝ} {θ ρ : ℝ}

def holeLog (T : ι → ι → Prop) (Λ : Finset ι) (z : Finset ι → ℝ) (A : Finset ι) :=
  Real.log (Xi T z Λ) - Real.log (Xi T z (Λ \ A))

def crossLog (T : ι → ι → Prop) (Λ : Finset ι) (z : Finset ι → ℝ) (A B : Finset ι) :=
  holeLog T Λ z A + holeLog T Λ z B - holeLog T Λ z (A ∪ B)

def bridges (T : ι → ι → Prop) (Λ A B : Finset ι) :=
  (Λ.powerset.filter (Conn T)).filter fun Y => ¬Disjoint A Y ∧ ¬Disjoint B Y

theorem holeLog_eq (T : ι → ι → Prop) (Λ : Finset ι) (z : Finset ι → ℝ) (A : Finset ι) :
    holeLog T Λ z A = ∑ Y ∈ Λ.powerset.filter (fun Y => ¬Disjoint A Y), jj T z Y := by
  have hf : (Λ \ A).powerset = Λ.powerset.filter (Disjoint A) := by
    ext Y
    simp only [mem_powerset,mem_filter,subset_iff,disjoint_left]
    grind
  rw [holeLog,← sum_jj,← sum_jj,hf,← sum_filter_add_sum_filter_not Λ.powerset (Disjoint A),
    add_sub_cancel_left]

theorem crossLog_eq (T : ι → ι → Prop) (Λ : Finset ι) (z : Finset ι → ℝ) (A B : Finset ι) :
    crossLog T Λ z A B = ∑ Y ∈ Λ.powerset.filter
      (fun Y => ¬Disjoint A Y ∧ ¬Disjoint B Y), jj T z Y := by
  simp only [crossLog,holeLog_eq,sum_filter,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun Y _ => ?_
  by_cases ha : Disjoint A Y <;> by_cases hb : Disjoint B Y <;> simp [disjoint_union_left,ha,hb]

theorem crossLog_connected (hr : ∀ x, T x x) (hs : ∀ x y, T x y → T y x)
    {z : Finset ι → ℝ} (hz : ∀ Z, ¬ Conn T Z → z Z = 0)
    (hp : ∀ X ⊆ Λ, 0 < Xi T z X) (A B : Finset ι) :
    crossLog T Λ z A B = ∑ Y ∈ bridges T Λ A B, jj T z Y := by
  rw [crossLog_eq]
  symm
  refine sum_subset ?_ ?_
  · intro Y hY
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨(mem_filter.mp h₁).1,h₂⟩
  · intro Y hY hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hY
    exact jj_zero_nonconn hr hs hz (fun X hx => hp X (hx.trans (mem_powerset.mp h₁)))
      (fun hc => hn (mem_filter.mpr ⟨mem_filter.mpr ⟨h₁,hc⟩,h₂⟩))

variable (h : HypR T Λ D (fun Y s => ((a Y s : ℝ) : ℂ)) ζ θ ρ)
include h

lemma HypR.pos_near : ∀ᶠ s in 𝓝 (0:ℝ), ∀ X ⊆ Λ, 0 < Xi T (fun Y => a Y s) X := by
  let z := fun Y s => ((a Y s : ℝ) : ℂ)
  simp_rw [← mem_powerset]
  refine (Filter.eventually_all_finset _).2 fun X hX => ?_
  have ht : ContinuousAt (fun s => Xi T (fun Y => a Y s) X) 0 := by
    have h₂ : ContinuousAt (fun s => (Xs T z X s).re) 0 :=
      Complex.continuous_re.continuousAt.comp (Xs_d2 h.d2 X).diff.continuousAt
    refine h₂.congr (Eventually.of_forall fun s => ?_)
    have h₃ : Xs T z X s = ((Xi T (fun Y => a Y s) X : ℝ) : ℂ) := (Xi_ofReal _ _).symm
    dsimp only
    rw [h₃,Complex.ofReal_re]
  exact ht.eventually_const_lt (Xi_pos h X (mem_powerset.mp hX))

theorem crossLog_jet (ha : ∀ Z, ¬ Conn T Z → ∀ s, a Z s = 0) (A B : Finset ι) :
    let f := fun s : ℝ => (crossLog T Λ (fun Y => a Y s) A B : ℂ)
    D2at f 0 ∧ J f 0 ≤ ∑ Y ∈ bridges T Λ A B, 6 * θ * Y.card * (2/ρ)^Y.card := by
  intro f
  let g := fun Y s => (jj T (fun Z => a Z s) Y : ℂ)
  have he : f =ᶠ[𝓝 0] fun s => ∑ Y ∈ bridges T Λ A B, g Y s := by
    filter_upwards [h.pos_near] with s hs
    unfold f g
    rw [crossLog_connected h.refl h.symm (fun Z hz => ha Z hz s) hs,Complex.ofReal_sum]
  have hjet (Y) (hy : Y ∈ bridges T Λ A B) :=
    jj_bound h (mem_powerset.mp (mem_filter.mp (mem_filter.mp hy).1).1)
  have hd (Y) (hy : Y ∈ bridges T Λ A B) : D2at (g Y) 0 := (hjet Y hy).1
  refine ⟨(D2at.sum _ hd).of_eventuallyEq he,?_⟩
  rw [J_congr he]
  exact (J_sum_le _ hd).trans (sum_le_sum fun Y hy => (hjet Y hy).2)

end
end ConformalPhi4.GasLog
