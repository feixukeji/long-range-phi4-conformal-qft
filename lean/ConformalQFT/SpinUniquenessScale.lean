import ConformalQFT.SpinUniquenessBudget

/-! Rescale the energy inequality by the cube of the number of sites
being tested. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology Griffiths SpinCompact
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

def error (C d t N : ℝ) := 39*C*t + (16 + 3/2*d + 3/2/t)*C/N

private lemma scale_algebra {N C t d Z X Y U A B H K : ℝ} (hn : 1 ≤ N)
    (hc : 0 ≤ C) (ht : 0 < t) (hd : 0 ≤ d) (hz : 0 < Z)
    (ha : A / Z ≤ C*N) (hb : B / Z ≤ C*N^2)
    (hh : H / Z ≤ 15*C*N^4) (hk : K / Z ≤ C*N^4)
    (h : 3*(d*N)^2 * X - 2*(d*N)^3 * Z ≤ 8*(B+A) + H / (N/t) + (N/t)^3 * U +
      3/2 * ((d*N)*A + (2*(Y-2*(d*N)*X+(d*N)^2*Z)+A)/(t/N) + (t/N)*(H+K))) :
    3*d^2 * (X/Z/N) - 2*d^3 ≤ error C d t N +
      3/t * (Y/Z/N^2 - 2*d*(X/Z/N) + d^2) + U/Z/t^3 := by
  have hp := zero_lt_one.trans_le hn
  have hA := (div_le_iff₀ hz).mp ha
  have hB := (div_le_iff₀ hz).mp hb
  have hH := (div_le_iff₀ hz).mp hh
  have hK := (div_le_iff₀ hz).mp hk
  have h1 : 8*(B+A) ≤ 16*C*N^2*Z := by
    linarith only [hA,hB,mul_nonneg (mul_nonneg hc hz.le)
      (show 0 ≤ N^2-N by nlinarith)]
  have h' : 3*(d*N)^2 * X - 2*(d*N)^3 * Z ≤
      16*C*N^2*Z + 15*C*N^4*Z / (N/t) + (N/t)^3 * U +
      3/2 * ((d*N)*(C*N*Z) + (2*(Y-2*(d*N)*X+(d*N)^2*Z)+C*N*Z)/(t/N) +
        (t/N)*(15*C*N^4*Z+C*N^4*Z)) := by
    refine h.trans ?_
    gcongr
  refine le_of_mul_le_mul_right ?_ (show 0 < N^3 * Z by positivity)
  unfold error
  convert! h' using 1 <;> field_simp
  ring

variable {s g m h C d t : ℝ} {E : Finset Site}

def forkProb (s : ℝ) {g : ℝ} (hg : 0 < g) (m h : ℝ) (B : Set E) :=
  forkW (shiftA s g m) (show 0 < g/4 by positivity) (rates s h) B / normalization s g m h E

def gap (s g m h : ℝ) (B : Set E) :=
  normInt s g m h (sumObs (diagonal B) (rates s h) 1 0) / Fintype.card B

def gapSq (s g m h : ℝ) (B : Set E) :=
  normInt s g m h (fun u => sumObs (diagonal B) (rates s h) 1 0 u ^ 2) / (Fintype.card B:ℝ)^2

lemma scaled_bound (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (hh : 0 ≤ h)
    (hc : 0 ≤ C) (h1 : ExpBound (finiteLaw s g m h E) 1 C)
    (h0 : ExpBound (finiteLaw s g m 0 E) 1 C) (B : Set E) (hn : 1 ≤ Fintype.card B)
    (hd : 0 ≤ d) (ht : 0 < t) :
    3*d^2 * gap s g m h B - 2*d^3 ≤ error (2000000*C) d t (Fintype.card B) +
      3/t * (gapSq s g m h B - 2*d * gap s g m h B + d^2) + forkProb s hg m h B / t^3 := by
  let N := (Fintype.card B:ℝ)
  have hn' : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  let K := 2000000*C
  have hk : 0 ≤ K := by unfold K; positivity
  let M := momentW (shiftA s g m) (g/4) (rates s h) (diagonal B)
  let Z := normalization s g m h E
  have hz : 0 < Z := normal_pos hs hg _ _ _
  have hM (i : ℕ) (hi : i+1 ≤ 4) : M (i+1) / Z ≤ K*N^(i+1) := diag_budget hs hg h1 h0 B 0 hi
  have ha : M 1 / Z ≤ K*N := by simpa only [zero_add,pow_one] using hM 0 (by norm_num)
  have hb : M 2 / Z ≤ K*N^2 := hM 1 (by norm_num)
  have hB : (M 4 + 6*M 3 + 7*M 2 + M 1)/Z ≤ 15*K*N^4 := by
    have hl (i : ℕ) (hi : i+1 ≤ 4) := (hM i hi).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hn' hi) hk)
    rw [add_div,add_div,add_div,mul_div_assoc,mul_div_assoc]
    linarith only [hl 0 (by norm_num),hl 1 (by norm_num),hl 2 (by norm_num),hl 3 (by norm_num)]
  have h := finite_inequality (shiftA s g m) (show 0 < g/4 by positivity) (rates_nn hs hh)
    (diag_support B) (mul_nonneg hd hp.le) (div_pos ht hp) (div_pos hp ht)
  exact scale_algebra hn' hk ht hd hz ha hb hB (diag_budget hs hg h1 h0 B 1 (k := 3)
    (by norm_num)) h

lemma forkProb_nn (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) (m : ℝ) (hh : 0 ≤ h) (B : Set E) :
    0 ≤ forkProb s hg m h B := by
  refine div_nonneg (tsum_nonneg fun n => Finset.sum_nonneg fun e _ =>
    mul_nonneg (coeff_nn (rates_nn hs hh) _) (forkMass_bounds ..).1) (normal_pos hs hg m h E).le

end
end ConformalQFT.Lattice.Uniqueness.Tangle
