import ConformalPhi4.Volume.InfiniteJet
import ConformalPhi4.Volume.LimitInput

/-! Support of a direction and distance to a hole, including real-valued gaps. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {X Y R : Finset Blk} {f : Sm} {d : ℝ} {k : ℕ}

def jetTail (v : Fin 3 → ℂ) := ‖v 1‖ + ‖v 2‖/2

lemma tail_le (v : Fin 3 → ℂ) : jetTail v ≤ jetSize v := by
  unfold jetTail jetSize; linarith [norm_nonneg (v 0)]

lemma tail_sub (u v : Fin 3 → ℂ) : jetTail (u-v) ≤ jetTail u + jetTail v := by
  simp only [jetTail,Pi.sub_apply]; linarith [norm_sub_le (u 1) (v 1),norm_sub_le (u 2) (v 2)]

lemma tail_times (u v : Fin 3 → ℂ) :
    jetTail (jetTimes u v) ≤ jetTail u * jetSize v + jetSize u * jetTail v := by
  let a := u 2*v 0
  let b := 2*(u 1*v 1)
  let c := u 0*v 2
  have h := (norm_add_le (a+b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  simp only [a,b,c,norm_mul,Complex.norm_ofNat] at h
  have h' := norm_add_le (u 1*v 0) (u 0*v 1)
  simp only [norm_mul] at h'
  simp [jetTimes,jetTail,jetSize]
  nlinarith [mul_nonneg (norm_nonneg (u 2)) (norm_nonneg (v 1)),
    mul_nonneg (norm_nonneg (u 1)) (norm_nonneg (v 2)),
    mul_nonneg (norm_nonneg (u 2)) (norm_nonneg (v 2)),
    mul_nonneg (norm_nonneg (u 1)) (norm_nonneg (v 1))]

def WeakGap (X Y : Finset Blk) (k : ℕ) := k = 0 ∨ BlockGap X Y (k+1:ℝ)

lemma weak_gap (h : Limit.Gap X Y d) : WeakGap X Y (⌊d⌋₊-1) := by
  rcases h with h | ⟨hd,h⟩
  · simp [WeakGap,h]
  by_cases hh : ⌊d⌋₊-1 = 0
  · exact Or.inl hh
  refine Or.inr fun x hx y hy => ?_
  obtain ⟨i,hi⟩ := h x hx y hy
  have ht : (1:ℕ) ≤ ⌊d⌋₊ := by omega
  refine ⟨i,le_trans ?_ hi⟩
  rw [Nat.cast_sub ht,Nat.cast_one,sub_add_cancel]
  gcongr; exact Nat.floor_le hd

lemma weak_power (_hd : 0 ≤ d) : (1:ℝ)/2^(⌊d⌋₊-1) ≤ 4 * 2^(-d) := by
  rw [one_div]
  have hh := Nat.lt_floor_add_one d
  have hu : (⌊d⌋₊:ℝ) ≤ ((⌊d⌋₊-1:ℕ):ℝ)+1 := by exact_mod_cast (by omega : ⌊d⌋₊ ≤ ⌊d⌋₊-1+1)
  rw [← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    show (4:ℝ) = 2^(2:ℝ) by norm_num,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

def InRange (R : Finset Blk) (f : Sm) :=
  (∀ x, C2 x f ≤ 2) ∧ ∀ x : Blk, x.lev = 0 → x ∉ R → C2 x.pos f = 0

lemma dir_range (hf : Limit.Direction R f) : InRange R f := by
  constructor
  · intro x
    refine (hf (block 0 x) rfl).trans ?_
    split <;> norm_num
  intro x hx hh
  exact le_antisymm (by simpa [hh] using hf x hx) (apply_nonneg _ _)

lemma range_add {v : Sm} (hf : Limit.Direction R f) (hv : Limit.Direction R v) : InRange R (f+v) := by
  constructor
  · intro x
    refine (map_add_le_add (C2 x) _ _).trans ?_
    have h₁ := hf (block 0 x) rfl
    have h₂ := hv (block 0 x) rfl
    change C2 x f ≤ _ at h₁
    change C2 x v ≤ _ at h₂
    split at h₁ <;> split at h₂ <;> linarith
  intro x hx hh
  exact le_antisymm ((map_add_le_add (C2 x.pos) _ _).trans (by
    rw [(dir_range hf).2 _ hx hh,(dir_range hv).2 _ hx hh,zero_add])) (apply_nonneg _ _)

lemma InRange.radius (hf : InRange R f) (A : D.Dynamics P ε) : ∀ b, C2 b f ≤ A.S.rg.t := by
  intro b
  refine (hf.1 b).trans ?_
  change 2 ≤ (P.L:ℝ)^((3+ε)/4)
  have h₁ : (16:ℝ) ≤ (P.L:ℝ) := (by norm_num : (16:ℝ) ≤ 65536).trans P.large
  have h₂ : (16:ℝ)^(1/2:ℝ) = 4 := by rw [← Real.sqrt_eq_rpow,Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  exact (show (2:ℝ) ≤ 16^(1/2:ℝ) by rw [h₂]; norm_num).trans
    ((Real.rpow_le_rpow (by norm_num) h₁ (by norm_num : (0:ℝ)≤1/2)).trans
      (Real.rpow_le_rpow_of_exponent_le P.L1.le (by linarith [A.S.small.range.1])))

end
end ConformalPhi4.Volume
