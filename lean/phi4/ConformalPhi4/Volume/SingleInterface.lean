import ConformalPhi4.Volume.Variance

/-! The sourced one-mark identity after removing the volume, at an
arbitrary starting depth n. No particular construction of the initial
representatives on winding sets is used. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m b : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {B : Finset Blk} {j : E3 → ℝ}
  {k : Data A} {w : ∀ a, Activities a} {y : Blk}

def runSingle (A : D.Dynamics P ε) (g m : ℝ) (n i : ℕ) (j : E3 → ℝ)
    (w : ∀ a, Activities a) (q : ℕ) :=
  run A q i (density₁ (sideAt P.L q i) A g m n j (w (sideAt P.L q i))) /
    run A q i (density₀ (sideAt P.L q i) A g m n)

def resultSingle (A : D.Dynamics P ε) (g m : ℝ) (n i : ℕ) (j : E3 → ℝ) (k : Data A) :=
  Complex.exp ((quadratic j (band A i):ℂ)/2) *
    endSingle A g m (n+i) (fun X => propagate A g m n j k i X 0)

lemma region_root (L : ℕ) (hy : y ∈ B) (i : ℕ) :
    (parentMark L)^[i] y ∈ regionAt L B i := by
  induction i with
  | zero => exact hy
  | succ i ih =>
    rw [Function.iterate_succ_apply',regionAt_succ]
    exact mem_image_of_mem _ (mem_image_of_mem _ ih)

theorem single_limit (room : MarkRoom A) (ht : TerminalRoom A) (he : P.A*ε ≤ P.cL)
    (hc : A.Critical g m) (n : ℕ) (hy : y ∈ B) (hj : Located B j)
    (hw : ∀ a, [NeZero a] → 29 ≤ a →
      NormBound A (2*P.κ) (w a) b ∧ Carries (w a) B ∧ AnchoredEq A (w a) k y)
    (hi : ∀ i, IsPoly P.L 0 (regionAt P.L B i) ∧
      AtMark A 0 (regionAt P.L B i) (propagate A g m n j k i)) (i : ℕ) :
    Tendsto (runSingle A g m n i j w) atTop (𝓝 (resultSingle A g m n i j k)) := by
  have hb : IsPoly P.L 0 B := (hi 0).1
  let u := fun q : ℕ => march A g m n j w i (q+3)
  let z := (parentMark P.L)^[i] y
  have hz : z ∈ regionAt P.L B i := region_root _ hy _
  have hq (q : ℕ) (ha : 29 ≤ q+3) := march_bound room he hc n hb hj
    (w := w) (b := b) (fun a _ ha => ⟨(hw a ha).1,(hw a ha).2.1⟩) i ha
  have hu : ∀ᶠ q in atTop, NormBound A (if i = 0 then 2*P.κ else P.κ) (u q) (marchBound A j b i) := by
    filter_upwards [eventually_ge_atTop 26] with q hh using (hq q (by omega)).1
  have hv : LocalLimit u z (fun X => propagate A g m n j k i X 0) := by
    refine local_of_anchor ((hi i).1.2 z hz) (hi i).2.1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 26] with q hh using (hq q (by omega)).2 z hz
    filter_upwards [eventually_ge_atTop 26] with q hh
    have hh' (a) [NeZero a] (ha : 29 ≤ a) : Corresponds A (2*P.κ) B y (w a) k :=
      ⟨(hw a ha).1.controlled,(hw a ha).1.2.1,(hw a ha).2⟩
    exact (march_eq hc room.triple he n hy hj hh' hi i (a := q+3) (by omega)).2.2.2
  have hf := (terminal_single_sum ht hc (n+i) hu hv).2
  refine (hf.const_mul (Complex.exp ((quadratic j (band A i):ℂ)/2))).congr' ?_
  filter_upwards [gain_eventually A i hj.1,eventually_ge_atTop 26] with q hg hh
  have hqa : 29 ≤ q+3 := by omega
  obtain ⟨hk,hB,_⟩ := hw (sideAt P.L q i) (hqa.trans (sideAt_ge P.odd.pos _ _))
  rw [runSingle,run₁ ht hc hqa room.triple he i n hb hj hk.controlled hB,hg,payoff₁]
  have hf' := forward_march A g m q n j w i 0
  rw [zero_add,Nat.add_zero n] at hf'
  exact congrArg (fun v => Complex.exp ((quadratic j (band A i):ℂ)/2) *
    markRatio (q+3) A g m (n+i) v) hf'.symm

omit [NeZero P.L] in
theorem MarkInput.single {C : ℝ} (H : MarkInput D P C) (h₁ : Boosted P 27) (h₂ : Boosted P 81) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P e) (g m : ℝ), A.Critical g m →
      ∀ (n i : ℕ) (B : Finset Blk) (v : Family A) (j : E3 → ℝ),
      Input A (2*P.κ) B v → Located B j → ∀ y ∈ B, ∀ [NeZero P.L],
        Tendsto (runSingle A g m n i j (fun a => initialMark a A (values v) y)) atTop
          (𝓝 (resultSingle A g m n i j (values v))) := by
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), P.A*e ≤ P.cL := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos P.clp P.Ap))] with e he
    rw [mul_comm]; exact (le_div_iff₀ P.Ap).mp (le_of_lt he)
  filter_upwards [H.iteration,markRoom_eventually h₁ h₂ D,terminal_eventually h₁ D,ht]
    with ε hi hm hu he A g m hc n i B v j hv hj y hy _
  refine single_limit (hm A) (hu A) he hc n hy hj (b := (large A 0 0 (2*P.κ) (values v)).toReal)
    (fun a _ ha => ⟨initialMark_norm a hv hy,Carries.initial hv y,initialMark_eq (by omega) hv hy⟩) ?_ i
  intro l
  obtain ⟨v',he',hv'⟩ := hi A g m hc n B v j hv hj l
  rw [← he']
  exact ⟨hv'.1,hv'.2.1⟩

end
end ConformalPhi4.Volume
