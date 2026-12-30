import ConformalPhi4.WardSourceTail
import ConformalPhi4.WardSourcePrefix

/-! A source sequence starting at time zero, using a fixed bound
in the initial segment and the exact projection after it. -/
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
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)

def initialBudget (D : DCutoff) (U : PairPlan P) (M T : ℝ) (r : ℕ) :=
  max (runPrice P (sourceBound U.src T) T) (max ((P.L:ℝ)^(r+1)) (prefixPrice D U M T r))

lemma prefix_room (A : D.Dynamics P ε) {l : ℕ} (hk : (P.L:ℝ)^l ≤ K) :
    1 ≤ K * (Abstract.shell P.L (scalingDimension ε))^l := by
  have hL := zero_lt_one.trans P.L1
  have hΔ : scalingDimension ε ≤ 1 := by unfold scalingDimension; linarith [A.S.small.range.1]
  have hh : (P.L:ℝ)⁻¹ ≤ Abstract.shell P.L (scalingDimension ε) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le P.L1.le (neg_le_neg hΔ)
  have hK := (pow_nonneg hL.le l).trans hk
  exact le_trans (by rw [← mul_pow,mul_inv_cancel₀ hL.ne',one_pow] :
    1 ≤ (P.L:ℝ)^l * ((P.L:ℝ)⁻¹)^l)
    (mul_le_mul hk (pow_le_pow_left₀ (by positivity) hh _) (by positivity) hK)

include F I cuts h room hu hs hT in
theorem source_sequence {R M : ℝ} {r : ℕ} {f : Test}
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    (hc : initialBudget D U M T r ≤ K) (n : ℕ) :
    let l := r+1
    let s := Abstract.shell P.L (scalingDimension ε)
    let ρ := Abstract.rate P.L (scalingDimension ε)
    ∃ c b e : ℕ → ℝ, Abstract.Source K s ρ c b e ∧ |c 0| + b 0 ≤ K ∧
      (∀ i < l, c i = 0 ∧ b i = prefixPrice D U M T r ∧ e i = prefixPrice D U M T r) ∧
      ∃ w : ℕ → A.RealV, ∀ i, b (l+i) = Anchored.size (w i).val ∧
        e (l+i) = Anchored.size (A.realEven (w i)).val ∧
        (c (l+i) • F.neutral (n+l) i + w i).val.val = Initial.run A g m n r f (l+i) ∧
        |(terminal A g m (n+l+i) (Initial.run A g m n r f (l+i))).re - c (l+i)| ≤ e (l+i) := by
  intro l s ρ
  obtain ⟨h₁,h₀⟩ := max_le_iff.mp hc
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₀
  obtain ⟨c,w,hc,hw,ha,hb,he⟩ := F.source_run I cuts h room hu hs hT h₁ hf hr ht n
  have p := budget A ((price_one _ _ _).trans h₁)
  have hq := ha.prefix p (prefix_room A h₂) hc hw
  let t := prefixPrice D U M T r
  refine ⟨Abstract.prepend l 0 c,Abstract.prepend l t (fun i => Anchored.size (w i).val),
    Abstract.prepend l t (fun i => Anchored.size (A.realEven (w i)).val),hq.source p,?_,?_,
    w,fun i => ?_⟩
  · simp only [Abstract.prepend_before _ _ (show 0 < l by unfold l; omega),abs_zero,zero_add]
    exact h₃
  · intro i hi
    simp only [Abstract.prepend_before _ _ hi,true_and]
    exact ⟨rfl,rfl⟩
  · simp only [Abstract.prepend_at,true_and]
    exact ⟨hb i,he i⟩

include F I cuts h room hu hs in
theorem sources_uniform (f : Test) (hf : HasCompactSupport f) :
    let s := Abstract.shell P.L (scalingDimension ε)
    let ρ := Abstract.rate P.L (scalingDimension ε)
    ∃ K : ℝ, ∃ r : ℕ, Abstract.Budget K s ρ ∧ Encloses (blocks r) f ∧
      ∀ n : ℕ, ∃ c b e : ℕ → ℝ, Abstract.Source K s ρ c b e ∧ |c 0| + b 0 ≤ K ∧
        ∀ i ≥ r+1, |(terminal A g m (n+i) (Initial.run A g m n r f i)).re - c i| ≤ e i := by
  obtain ⟨R,M,hf'⟩ := boundedTest_of_compact hf
  obtain ⟨r,hr⟩ := exists_nat_gt (R+2)
  let T := mass (f ∘ euclid)
  have ht : 0 ≤ T := integral_nonneg fun _ => abs_nonneg _
  let K := initialBudget D U M T r
  have hk : 1 ≤ K := (price_one _ _ _).trans (le_max_left _ _)
  refine ⟨K,r,budget A hk,encloses_blocks hr.le hf'.1,?_⟩
  intro n
  obtain ⟨c,b,e,p,h₀,_,w,hw⟩ := F.source_sequence I cuts h room hu hs ht hf' hr.le le_rfl
    (le_rfl : initialBudget D U M T r ≤ K) n
  refine ⟨c,b,e,p,h₀,fun i hi => ?_⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [← Nat.add_assoc]
  exact (hw a).2.2.2

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
