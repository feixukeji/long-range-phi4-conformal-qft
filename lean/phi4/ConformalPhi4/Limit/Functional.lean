import ConformalPhi4.Limit.Center

/-! 单块权归一化后，末端求值和常数系数的代价不含 L 的正幂。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C b : ℝ} {A : D.Dynamics P ε} {i : ℕ} {X : Finset Blk}

def localSize (w : Center A) (X : Finset Blk) :=
  (fieldNorm A.S.rg.h P.κ (w.val X)).toReal

lemma localSize_eq (w : Center A) (X : Finset Blk) :
    ENNReal.ofReal (localSize w X) = fieldNorm A.S.rg.h P.κ (w.val X) := by
  apply ENNReal.ofReal_toReal
  have h := Dynamics.rep_field w X
  rw [congrFun (Dynamics.rep_eq w) X] at h
  exact h

lemma localSize_zero (w : Center A) (X : Finset Blk) (h : ¬ IsPoly P.L 0 X ∨ origin 0 ∉ X) :
    localSize w X = 0 := by
  have eq : w.val X = fun _ => 0 := funext (h.elim
    (fun hn => (Anchored.spec w).support X hn) (fun hn => (Anchored.spec w).anchor X hn))
  simp [localSize,eq,fieldNorm]

theorem center_sum (w : Center A) (hb : 0 ≤ b) (hL : b ≤ base P)
    (S : Finset (Finset Blk)) :
    ∑ X ∈ S, b^X.card * localSize w X ≤ b * normH w := by
  let V := insert (origin 0) ((S.biUnion id).filter fun x => x.lev = 0)
  have hv : Layer V := fun x hx => (mem_insert.mp hx).elim
    (fun he => by rw [he]; rfl) (fun he => (mem_filter.mp he).2)
  have hn : polymerNorm P.L 0 0 (fun X => ENNReal.ofReal |localSize w X|) ≤
      ENNReal.ofReal (normH w * base P) := by
    rw [← size_val]
    simp only [show ∀ X, |localSize w X| = localSize w X from fun _ => abs_of_nonneg ENNReal.toReal_nonneg]
    exact polymerNorm_mono_poly (v := fun X => fieldNorm A.S.rg.h P.κ (w.val X))
      fun X _ => (localSize_eq w X).le
  have hp (X) (h : localSize w X ≠ 0) : IsPoly P.L 0 X ∧ origin 0 ∈ X :=
    ⟨by_contra fun ht => h (localSize_zero w X (.inl ht)),
      by_contra fun ht => h (localSize_zero w X (.inr ht))⟩
  have h₀ (X) : 0 ≤ localSize w X := ENNReal.toReal_nonneg
  have hs := finite_pinned (mul_nonneg (normH_nonneg w) (base_pos P).le) hn hv
    (fun X h => localSize_zero w X (.inl fun h' => h h'.1)) (mem_insert_self _ _)
  simp only [abs_of_nonneg (h₀ _)] at hs
  let T := S.filter fun X => localSize w X ≠ 0
  have ht : T ⊆ V.powerset.filter (fun X => origin 0 ∈ X) := by
    intro X hX
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(hp X h₂).2⟩
    exact fun y hy => mem_insert_of_mem (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨X,h₁,hy⟩,(hp X h₂).1.2 y hy⟩)
  rw [← sum_filter_of_ne (p := fun X => localSize w X ≠ 0)
    (fun X _ h he => h (mul_eq_zero_of_right _ he))]
  apply le_of_mul_le_mul_left _ (base_pos P)
  rw [mul_sum,mul_left_comm,mul_comm (base P) (normH w)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg ht (fun X _ _ => mul_nonneg (by positivity) (h₀ X))).trans hs) hb)
  rw [mul_sum]
  refine sum_le_sum fun X hx => ?_
  have hc := card_pos.mpr (hp X (mem_filter.mp hx).2).1.1.1
  change base P * (_ * _) ≤ b * (base P^X.card * _)
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h₀ _)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rw [hm,pow_succ,pow_succ]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hL m)
    (mul_nonneg hb (base_pos P).le)
  linarith

theorem local_value (w : Center A) {X : Finset Blk} (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    ‖w.val X φ‖ ≤ localSize w X * largeReg P.κ φ := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (show 0 ≤ localSize w X from ENNReal.toReal_nonneg) (show 0 ≤ largeReg P.κ φ from (Real.exp_pos _).le))).mp
  rw [ENNReal.ofReal_mul (show 0 ≤ localSize w X from ENNReal.toReal_nonneg),localSize_eq]
  refine le_trans ?_ (fieldJet_le_fieldNorm_mul _ _ _ φ)
  obtain ⟨U,hU⟩ := (Anchored.spec w).regular X
  rw [← hU]
  have h := value_le_zero (U.shift φ) A.S.rg.h
  rw [zeroFieldNorm,fieldJet_shift,add_zero] at h
  simpa only [Activity.shift,add_zero] using h

def read (A : D.Dynamics P ε) (g μ : ℝ) (i : ℕ) (w : Center A) :=
  (terminal A g μ i w.val).re

theorem Terminal.center_bound (h : Terminal A g μ C i) (w : Center A) :
    Summable (fun X => w.val X 0 * hole A g μ i X) ∧ |read A g μ i w| ≤ 2 * normH w := by
  have hs := summable_of_sum_le (fun X => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (center_sum w zero_le_two (base_two P))
  have ht (X) : ‖w.val X 0 * hole A g μ i X‖ ≤ 2^X.card * localSize w X := by
    by_cases hx : IsPoly P.L 0 X
    · have hu := local_value w (X := X) 0
      simp [largeReg,gradientEnergy] at hu
      rw [norm_mul,mul_comm]
      exact mul_le_mul (h.bound _ hx.2) hu (norm_nonneg _) (by positivity)
    rw [(Anchored.spec w).support X hx,zero_mul,norm_zero]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hv := hs.of_norm_bounded ht
  refine ⟨hv,(Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hv.norm).trans
    ((hv.norm.tsum_le_tsum ht hs).trans ?_))⟩
  exact Real.tsum_le_of_sum_le (fun _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (center_sum w zero_le_two (base_two P))

set_option maxHeartbeats 1000000 in
theorem Terminal.read_sub (h : Terminal A g μ C i) (w u : Center A) (r : ℝ) :
    read A g μ i (w-r • u) = read A g μ i w - r * read A g μ i u := by
  have h₁ := (h.center_bound w).1
  have h₂ := ((h.center_bound u).1).mul_left (r:ℂ)
  have he : terminal A g μ i (w-r • u).val =
      terminal A g μ i w.val - (r:ℂ) * terminal A g μ i u.val := by
    rw [terminal,terminal,terminal,← tsum_mul_left,← h₁.tsum_sub h₂]
    refine tsum_congr fun X => ?_
    change (w.val X 0 - r • u.val X 0) * _ = _
    simp only [Complex.real_smul,sub_mul,mul_assoc]
  unfold read
  rw [he]; simp

theorem local_average (w : Center A) (X : Finset Blk) (hx : Layer X) :
    ‖∫ ζ, w.val X (restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ) ∂A.J.M.P‖ ≤
      localSize w X * 2^X.card := by
  obtain ⟨hi,_,_,hh,_⟩ := A.local_est.regulator X 0 hx 0
  simp only [add_zero] at hi hh
  have h0 : largeReg (2*P.κ) (0 : BMS.Field A.S.rg.σ A.S.rg.hσ X) = 1 := by
    simp [largeReg,gradientEnergy]
  erw [h0,mul_one] at hh
  refine (norm_integral_le_of_norm_le (hi.const_mul (localSize w X))
    (Eventually.of_forall fun ζ => local_value w (X := X) (restrictSmooth _ _ _ ζ))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh ENNReal.toReal_nonneg

end
end ConformalPhi4.Limit
