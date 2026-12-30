import ConformalPhi4.WardMobilePieces

/-! Splice the finite prefix and the projected source in a common
data space. The tail retains its actual moving anchor and operator. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U)
    (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    (hT : 0 ≤ T) (hR : RegionSmall P B ε) (hk : mobileBudget D U M T r ≤ K)

def RealizesStep (A : D.Dynamics P ε) (g m C B : ℝ) (k : ℕ)
    (X : Finset Blk) (j : E3 → ℝ) (a c d b e : ℝ) (w w' : Data A) :=
  ∃ y ∈ X, ∃ W : MobileStep A g m C B k y X j a, ∃ u : RealAt A y,
    w = u.val.val ∧ AtMark A 0 X u.val.val ∧ w' = (W.update c u.val).val ∧
    d = W.scalar u.val ∧ b = Anchored.size u.val ∧ e = Anchored.size (Anchored.even u.val)

structure MobileSource (A : D.Dynamics P ε) (g m C B : ℝ) (U : PairPlan P)
    (M T K : ℝ) (n r : ℕ) (x : R3) (f : Test) where
  c : ℕ → ℝ
  b : ℕ → ℝ
  e : ℕ → ℝ
  w : ℕ → Data A
  source : Abstract.Source K (Abstract.shell P.L (scalingDimension ε))
    (Abstract.rate P.L (scalingDimension ε)) c b e
  start : |c 0| + b 0 ≤ K
  early : ∀ i < mobileDepth r, c i = 0 ∧ b i = mobilePrefix D U M T r ∧
    e i = mobilePrefix D U M T r ∧ c (i+1) = 0 ∧
    w i = mobileRun A g m n r x f i ∧
    w (i+1) = shellImage A g m (n+i) (atSource A f i) (w i)
  tail : ∀ i ≥ mobileDepth r, RealizesStep A g m C B (n+i) (mobileRegion P.L x r i)
    (atSource A f i) (sourceBound U.src T) (c i) (c (i+1)-c i) (b i) (e i) (w i) (w (i+1))

lemma MobilePath.realizes {j : E3 → ℝ} {X : Finset Blk}
    (V : MobilePath A g m C B n y X j (sourceBound U.src T))
    (hX : IsPoly P.L 0 X) (hx : y ∈ X) (h₈ : X.card ≤ 8) (i : ℕ) :
    RealizesStep A g m C B (n+i) (regionAt P.L X i) (sourceAt P.L (scalingDimension ε) j i)
      (sourceBound U.src T) (V.c i) (V.c (i+1)-V.c i) (V.total i) (V.part i)
      (V.w i).val.val (V.w (i+1)).val.val :=
  ⟨_,(mobile_regions hX hx h₈ i).2.1,V.W i,V.w i,rfl,V.at_region i,
    congrArg Subtype.val (V.update i),V.scalar i,rfl,rfl⟩

open Abstract (prepend prepend_at prepend_before)

include G hf hr ht hT hR hk in
theorem Context.mobile_source (n : ℕ) :
    Nonempty (MobileSource A g m C B U M T K n r x f) := by
  let l := mobileDepth r
  obtain ⟨_,V,hc,hv,hs,hb⟩ := G.mobile_sequence hf hr hT ht hR hk n
  let w (i : ℕ) := if i < l then mobileRun A g m n r x f i else (V.w (i-l)).val.val
  have hw (i : ℕ) : w (l+i) = (V.w i).val.val := by
    unfold w; rw [if_neg (by omega),Nat.add_sub_cancel_left]
  refine ⟨⟨_,_,_,w,hs,hb,?_,?_⟩⟩
  · intro i hi
    change i < l at hi
    have h (a : ℕ) (ha : a ≤ l) :
        prepend l 0 V.c a = 0 ∧ w a = mobileRun A g m n r x f a := by
      rcases lt_or_eq_of_le ha with hl|hl
      · exact ⟨prepend_before _ _ hl,if_pos hl⟩
      subst a
      exact ⟨(prepend_at l V.c 0 0).trans hc,(hw 0).trans hv⟩
    exact ⟨(h i hi.le).1,prepend_before _ _ hi,prepend_before _ _ hi,(h _ hi).1,(h i hi.le).2,by
      rw [(h _ hi).2,(h i hi.le).2,mobileRun,propagate]; rfl⟩
  intro i hi
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ i from hi)
  have hx := mobile_region P x r l
  have h := V.realizes hx.1 hx.2.1 (mobile_small P x r) i
  simp only [mobileRegion,atSource,region_add,source_add,Nat.add_assoc] at h
  rw [Nat.add_assoc l i 1,hw,hw]
  simp only [l,prepend_at]
  exact h

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
