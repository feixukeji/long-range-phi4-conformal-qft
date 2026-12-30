import ConformalPhi4.Volume.Route

/-! Exact finite-volume iteration from an arbitrary starting depth. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Tiling Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {q n k : ℕ} {B : Finset Blk} {j : E3 → ℝ}

def vacAll (A : D.Dynamics P ε) (g m : ℝ) (q : ℕ) : ℕ → ℕ → ℂ
  | n, 0 => density₀ (q+3) A g m n 0
  | n, k+1 => vacuum (sideAt P.L q k) A g m n * vacAll A g m q (n+1) k

def gainAll (A : D.Dynamics P ε) (q : ℕ) : ℕ → (E3 → ℝ) → ℂ
  | 0, _ => 1
  | k+1, j => gain (sideAt P.L q k) A j * gainAll A q k (nextSource P.L (scalingDimension ε) j)

def forward (A : D.Dynamics P ε) (g m : ℝ) (q : ℕ) :
    (k : ℕ) → ℕ → (E3 → ℝ) → Activities (sideAt P.L q k) → Activities (q+3)
  | 0, _, _, w => w
  | k+1, n, j, w => forward A g m q k (n+1) (nextSource P.L (scalingDimension ε) j)
      (torusOne (sideAt P.L q k) A g m n j w)

def payoff₁ (A : D.Dynamics P ε) (g m : ℝ) (q k n : ℕ) (j : E3 → ℝ)
    (w : Activities (sideAt P.L q k)) :=
  markRatio (q+3) A g m (n+k) (forward A g m q k n j w)

lemma payoff₁_step (A : D.Dynamics P ε) (g m : ℝ) (q k n : ℕ) (j : E3 → ℝ)
    (w : Activities (sideAt P.L q (k+1))) :
    payoff₁ A g m q (k+1) n j w =
      payoff₁ A g m q k (n+1) (nextSource P.L (scalingDimension ε) j)
        (torusOne (sideAt P.L q k) A g m n j w) := by
  unfold payoff₁; rw [forward,show n+(k+1) = n+1+k by omega]

lemma forward_march (A : D.Dynamics P ε) (g m : ℝ) (q n : ℕ) (j : E3 → ℝ)
    (w : ∀ a, Activities a) (k i : ℕ) :
    forward A g m q k (n+i) (sourceAt P.L (scalingDimension ε) j i)
        (march A g m n j w i (sideAt P.L q k)) = march A g m n j w (i+k) (q+3) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [forward,show i+(k+1) = i+1+k by omega,← ih (i+1),sourceAt_succ,march,Nat.add_assoc n i 1]
    rfl

lemma density₁_zero (A : D.Dynamics P ε) (g m : ℝ) (n q : ℕ) (j : E3 → ℝ)
    (w : Activities (q+3)) :
    density₁ (q+3) A g m n j w 0 / density₀ (q+3) A g m n 0 = markRatio (q+3) A g m n w := by
  have hz : smearSource j 0 = 0 := by simp [smearSource]
  rw [density₁,hz,Complex.ofReal_zero,Complex.exp_zero,one_mul]; rfl

omit [NeZero P.L] in
lemma next_poly (ho : Odd P.L) (h : IsPoly P.L 0 B) : IsPoly P.L 0 (nextRegion P.L B) :=
  isPoly_blockAtLayer ho.pos (cover_poly ho h)

variable (room : TerminalRoom A) (hc : A.Critical g m) (hq : 29 ≤ q+3)
  (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)
include room hc hq

theorem vacAll_ne (n k : ℕ) : vacAll A g m q n k ≠ 0 := by
  induction k generalizing n with
  | zero => rw [vacAll]; exact terminal_ne room hc n hq
  | succ k ih =>
    rw [vacAll,vacuum]
    exact mul_ne_zero (Slice.total_ne _) (ih _)

include H he

omit room in
theorem route₀ (n k : ℕ) :
    Route A q k (density₀ (sideAt P.L q k) A g m n) (vacAll A g m q n k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have ha := hq.trans (sideAt_ge P.odd.pos q k)
    rw [vacAll]
    exact (ih (n+1)).advance _ (fun _ hp => int₀ ha hc n H he hp)
      (fun _ hp => density₀_step ha hc n H he hp)

theorem route₁ (k n : ℕ) {w : Activities (sideAt P.L q k)}
    (hb : IsPoly P.L 0 B) (hj : Located B j) (hw : Controlled (2*P.κ) w) (hy : Carries w B) :
    Route A q k (density₁ (sideAt P.L q k) A g m n j w)
      (gainAll A q k j * vacAll A g m q n k * payoff₁ A g m q k n j w) := by
  induction k generalizing n j B with
  | zero =>
    rw [Route,payoff₁,Nat.add_zero n,forward,gainAll,one_mul,vacAll]
    erw [← density₁_zero A g m n q j w]
    exact (mul_div_cancel₀ _ (show density₀ (q+3) A g m n 0 ≠ 0 from terminal_ne room hc n hq)).symm
  | succ k ih =>
    have ha := hq.trans (sideAt_ge P.odd.pos q k)
    obtain ⟨y,hY⟩ := hb.1.1
    have hs := hy.source P.odd hj
    have hu := (torusOne_controlled ha hc n H he hw hj.1 hs).mono (by linarith [P.κp] : P.κ ≤ 2*P.κ)
    have ht := ih (n+1) (next_poly (P := P) P.odd hb) (hj.next P.odd (scalingDimension ε)) hu
      (hy.one A g m n j)
    rw [gainAll,vacAll,payoff₁_step]
    have eq (a b c d e : ℂ) : a*b*(c*d)*e = a*c*(b*d*e) := by ring
    rw [eq]
    exact ht.advance _ (fun _ hp => int₁ ha hc n H he hp hw hj.1 hs (hy y hY))
      (fun _ hp => density₁_step ha hc n H he hp hw hj.1 hs (hy y hY))

theorem run₁ (k n : ℕ) {w : Activities (sideAt P.L q k)}
    (hb : IsPoly P.L 0 B) (hj : Located B j) (hw : Controlled (2*P.κ) w) (hy : Carries w B) :
    run A q k (density₁ (sideAt P.L q k) A g m n j w) /
      run A q k (density₀ (sideAt P.L q k) A g m n) = gainAll A q k j * payoff₁ A g m q k n j w := by
  rw [(route₁ room hc hq H he k n hb hj hw hy).value,(route₀ hc hq H he n k).value,
    mul_right_comm,mul_div_cancel_right₀ _ (vacAll_ne room hc hq n k)]

end
end ConformalPhi4.Volume
