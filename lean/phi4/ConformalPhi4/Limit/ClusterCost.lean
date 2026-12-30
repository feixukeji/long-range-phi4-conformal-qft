import ConformalPhi4.Limit.Distant

/-! 带源响应与共同无源读数的差。只在所有步均不接触时使用；
近处另用 powers_bound。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Polymer Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ H C R T U c d K : ℝ} {A : D.Dynamics P ε} {B B' X : Finset Blk}
  {j : E3 → ℝ} {w v : Data A} {M r : ℕ} {f : Test}

def pairPrice (a c K T U : ℝ) (M : ℕ) :=
  (2+|K|) * (a^M*T) * (a^M*U) + ∑ i ∈ range M, joinPrice a c T U M i

theorem both_error (hs : P.starCost * ε^(9/4:ℝ) ≤ 1)
    (src : SourceEstimate D P ε R H) (sh : ShiftEstimate D P ε C)
    (hm : MergeEstimate D P ε 0 R c) (hc : A.Critical g μ) (ht : Terminal A g μ K M)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hc' : 0 ≤ c) (hw : Ready A B w T)
    (hv : Ready A B' v U) (hj : Located B j) (hR : mass j ≤ R)
    (hd : 1 ≤ d) (hgap : BlockGap B B' ((3*P.L:ℝ)^M*d)) :
    ‖both A g μ M j w v - terminal A g μ M (propagate A g μ 0 0 v M) *
      terminal A g μ M (propagate A g μ 0 j w M)‖ ≤ pairPrice (H*R+C) c K T U M * 2^(-d/2) := by
  have hr : 0 ≤ R := (integral_nonneg fun _ => abs_nonneg _).trans hR
  have hw' := hw.run hs src sh hc hj hR hH hC 0 M
  have hv' := hv.run hs src sh hc (located_zero _) (by simpa [mass] using hr) hH hC 0 M
  have hg := region_separation P.odd hgap hd (le_refl M)
  have he := ht.separate_error hw'.poly hv'.poly hg hw'.atMark hv'.atMark hw'.nn hv'.nn
    (hw'.zeroSize hs) (hv'.zeroSize hs)
  rw [both,add_sub_right_comm,pairPrice,add_mul,sum_mul]
  refine (norm_add_le ..).trans (add_le_add (he.trans ?_)
    ((norm_sum_le ..).trans (sum_le_sum fun i hi =>
      join_price hs src sh hm hc ht hH hC hc' hw hv hj hR hd hgap i (mem_range.mp hi))))
  have h := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -d ≤ -d/2)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) hw'.nn) hv'.nn).trans_eq (by ring)

def gaussPrice (D : DCutoff) (Δ : ℝ) (L M : ℕ) (f : Test) :=
  Real.exp (variance D Δ L 0 M f / 2)

lemma zero_laplace (A : D.Dynamics P ε) (g μ : ℝ) (r M : ℕ) (f : Test) :
    laplace A g μ 0 M r f = gaussPrice D (scalingDimension ε) P.L M f *
      (terminal A g μ M (propagate A g μ 0 (f ∘ euclid) (unitMark A g μ 0 (blocks r)) M)).re := by
  unfold laplace transform run
  rw [show H D (dim_lower A) P.L1.le 0 f = 0 from offset_empty A f,move_zero,Nat.zero_add]
  rfl

lemma zero_inserted (A : D.Dynamics P ε) {v : Data A} (g μ : ℝ) (r M : ℕ) (f : Test)
    (hap : Apart (Tch P.L) X (blocks r)) (hv : ∀ Y, Y ≠ X → ∀ φ, v Y φ = 0) :
    inserted A g μ 0 M (blocks r) f (offset A 0 f) v =
      (gaussPrice D (scalingDimension ε) P.L M f : ℂ) *
        both A g μ M (f ∘ euclid) (unitMark A g μ 0 (blocks r)) v := by
  have hz (j) : terminal A g μ M (propagate A g μ 0 j 0 M) = 0 := by
    rw [propagate_zero,terminal]; simp
  simp only [inserted,offset_empty,propagate.eq_1,move_zero,contact_empty (A := A) (g := g) (μ := μ) hap hv,
    Nat.zero_add,hz,add_zero,run,both,jointStep,joinedMark,gaussPrice]

lemma ratio_bound {z a y : ℂ} {G B : ℝ} (hg : 0 < G) (hz : 1 ≤ G*z.re) (he : z.im = 0)
    (h : ‖a - y*z‖ ≤ B) :
    |((G:ℂ)*a).re / (G*z.re) - y.re| ≤ G*B := by
  rw [div_sub' (zero_lt_one.trans_le hz).ne',abs_div,abs_of_pos (zero_lt_one.trans_le hz)]
  refine (div_le_self (abs_nonneg _) hz).trans ?_
  have hh := (Complex.abs_re_le_norm (a-y*z)).trans h
  simp only [Complex.sub_re,Complex.mul_re,he,mul_zero,sub_zero] at hh
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,show G*a.re-(G*z.re)*y.re = G*(a.re-y.re*z.re) by ring,abs_mul,
    abs_of_pos hg]
  exact mul_le_mul_of_nonneg_left hh hg.le

end
end ConformalPhi4.Limit
