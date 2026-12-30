import ConformalPhi4.Limit.Corner
import ConformalPhi4.Limit.Terminal
import ConformalPhi4.Abstract.Basic

/-! (4.2) 中标记一步的收缩部分。在中心锚块上，常数项的整个像
只有一个自由坐标。这里不把它直接认作下一层的单位。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ R K C c b γ : ℝ} {A : D.Dynamics P ε} {B Z : Finset Blk}
  {k : Family A} {j : E3 → ℝ}

def origin (i : ℕ) := Volume.block i 0

lemma center_image (P : Plan N) {X : Finset Blk} (hx : IsPoly P.L 0 X)
    (h : origin 0 ∈ X) (hc : X.card ≤ 8) : cover P.L X = {origin 1} := by
  have hp (x) (hX : x ∈ X) : up (L := P.L) x = origin 1 := by
    refine Blk.ext (congrArg (· + 1) (hx.2 _ hX)) (funext fun i => ?_)
    have he := polymer_diameter P.odd.pos hx hX h i
    have hd : |x.pos i| ≤ (16:ℤ) := by
      have h : |(x.pos i:ℝ)| ≤ 16 := by
        have hs : (X.card:ℝ) ≤ 8 := by exact_mod_cast hc
        simp only [origin,Volume.block,Pi.zero_apply,Int.cast_zero,sub_zero] at he
        linarith
      exact_mod_cast h
    have hl : (180:ℤ) ≤ P.L := by exact_mod_cast P.L180
    change (x.pos i + (P.L:ℤ)/2)/P.L = 0
    have := abs_le.mp hd
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  ext y
  rw [cover,mem_image,mem_singleton]
  exact ⟨fun ⟨x,hX,he⟩ => he.symm.trans (hp x hX),fun he => ⟨_,h,(hp _ h).trans he.symm⟩⟩

lemma constant_off (hk : Volume.Input A P.κ {origin 0} k) (g μ : ℝ) (n : ℕ)
    (hz : Z ≠ {origin 1}) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Z) :
    constantTerm A g μ n (values k) Z φ = 0 := by
  unfold constantTerm
  split
  swap
  · rfl
  refine mul_eq_zero_of_left (sum_eq_zero fun X hx => ?_) _
  obtain ⟨_,hc,hX⟩ := mem_filter.mp hx
  have he (φ) : values k X φ = 0 := by
    by_cases hp : IsPoly P.L 0 X
    · exact hk.2.1.2.1 X (fun h => hz (hX.symm.trans
        (center_image P hp (singleton_subset_iff.mp h) hc))) _
    exact hk.2.1.1 _ hp _
  simp only [coefficient,he,integral_zero,zero_mul]

lemma constant_regular (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (w : Data A)
    (Z : Finset Blk) : Regular (constantTerm A g μ n w Z) := by
  unfold constantTerm
  split
  swap
  · exact Regular.const _
  apply Regular.mul (Regular.const _)
  apply Regular.exp
  apply Regular.neg
  unfold constantTerm.coarsePotentialAll
  refine Regular.sum _ fun l hl => ?_
  simp only [dif_pos hl]
  have ht := A.trace_bound (X := {l}) (i := l.lev) (by simp)
  exact (ht.potential_regular MeasurableSet.univ _ _ _).restrict (singleton_subset_iff.mpr hl)

def loss (L : ℕ) (K b ε γ : ℝ) : ℝ := b * ε^(1/4:ℝ) + K * (L:ℝ)^(-γ)

set_option maxHeartbeats 1000000 in
theorem projection_free (hp : ProjectionEstimate D P ε K c) (hr : D.RestBound P 10 ε b)
    (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (n : ℕ) (hk : Volume.Input A P.κ B k)
    (hB : (cover P.L B).card ≤ 8) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hγ : γ = scalingDimension ε ∨ (Parity A 1 (values k) ∧ γ = 2*scalingDimension ε)) :
    large A 1 0 P.κ (oneMark A g μ n 0 (values k) - constantTerm A g μ n (values k)) ≤
      ENNReal.ofReal (loss P.L K b ε γ) * large A 0 0 P.κ (values k) := by
  obtain ⟨y,hy⟩ := hk.1.1.1
  have ha (X) (h : y ∉ X) (φ) : k X φ = 0 :=
    hk.2.1.2.1 X (fun h' => h (h' hy)) _
  obtain ⟨H,hH,⟨T⟩⟩ := hc.step_line he n k hk.2.1.1 hk.2.2.1 ha
  have hm := (hp A g μ hc n B k hk hB y hy H T hH γ hγ).1
  have ht := (hr A g μ hc n y k H T hH hk.2.1.1 ha hk.2.2.1 hk.2.2.2 0 (by norm_num)).1
  have hv := T.bare_regular A.local_est P.κp.le A.alpha_nonneg (h_positive A)
    (show 0 ≤ scalingDimension ε by linarith [dim_lower A]) (supported_finite P.odd.pos hk.2.1.1 hk.2.2.1) ha
  let v := constantTerm A g μ n (values k)
  have hu := globalCost_sum (L := P.L) (F := T.marked-T.bare) (G := T.bare-v)
    0 A.S.rg.h (some P.κ)
    (fun X h => ((T.regular_marked X).sub (hv X h)).fixed.smooth 0)
    (fun X h => ((hv X h).sub (constant_regular A g μ n _ X)).fixed.smooth 0)
  rw [sub_add_sub_cancel] at hu
  have hε := A.S.small.range.1
  rw [oneMark_zero hc T hH hk.2.1.1,loss,
    ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  exact hu.trans (add_le_add ht hm)

theorem projection_source (hp : ProjectionEstimate D P ε K c) (hr : D.RestBound P 10 ε b)
    (src : SourceEstimate D P ε R C) (hc : A.Critical g μ) (he : P.A*ε ≤ 1)
    (n : ℕ) (hk : Volume.Input A P.κ B k) (hB : (cover P.L B).card ≤ 8)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (hC : 0 ≤ C) (hj : Located B j) (ht : mass j ≤ R)
    (hγ : γ = scalingDimension ε ∨ (Parity A 1 (values k) ∧ γ = 2*scalingDimension ε)) :
    large A 1 0 P.κ (oneMark A g μ n j (values k) - constantTerm A g μ n (values k)) ≤
      ENNReal.ofReal (C * mass j + loss P.L K b ε γ) * large A 0 0 P.κ (values k) := by
  have hm : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  have hs := src A g μ hc n _ (Or.inl rfl) B k hk
  obtain ⟨hw,hj',_⟩ := hs j hj ht
  have hv := (hs 0 (located_zero _) (by simpa [mass] using hm.trans ht)).1
  have hu := large_add (u := oneMark A g μ n j (values k) - oneMark A g μ n 0 (values k))
    (v := oneMark A g μ n 0 (values k) - constantTerm A g μ n (values k))
    (fun X => (hw.2.2 X).sub (hv.2.2 X))
    (fun X => (hv.2.2 X).sub (constant_regular A g μ n _ X))
  rw [sub_add_sub_cancel] at hu
  have hε := A.S.small.range.1
  rw [ENNReal.ofReal_add (by positivity) (by unfold loss; positivity),add_mul]
  exact hu.trans (add_le_add hj'.1 (projection_free hp hr hc he n hk hB hK hb hγ))

lemma eventually_loss {L : ℕ} (hl : 1 < (L:ℝ)) (b : ℝ)
    (hK : K < (L:ℝ)^Abstract.η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ γ : ℝ, γ ≤ 2 →
      loss L K b ε γ ≤ (L:ℝ)^(-γ + Abstract.η) := by
  have hl' := zero_lt_one.trans hl
  have hp := mul_pos (sub_pos.mpr hK) (Real.rpow_pos_of_pos hl' (-2))
  have h : Continuous (fun ε : ℝ => b * ε^(1/4:ℝ)) := by fun_prop (disch := norm_num)
  have h₀ : b * (0:ℝ)^(1/4:ℝ) = 0 := by norm_num [Real.zero_rpow]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    ((h.tendsto 0).eventually_le_const (h₀.trans_lt hp))] with ε he
  intro γ hγ
  rw [loss,Real.rpow_add hl']
  have h' := he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hl.le (neg_le_neg hγ)) (sub_nonneg.mpr hK.le))
  linarith

end
end ConformalPhi4.Limit
