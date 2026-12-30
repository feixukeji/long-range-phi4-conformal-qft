import ConformalPhi4.Limit.AnchorGap

/-! 两洞关联差的根和，包含支集接触而分离项为零的情形。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ R M c C T : ℝ} {A : D.Dynamics P ε} {B : Finset Blk}
  {k : Family A} {f : Test} {j : E3 → ℝ} {w : Data A} {i r : ℕ}

lemma pinned_eight (hb : IsPoly P.L 0 B) (hw : AtMark A 0 B w)
    (ht : 0 ≤ T) (hc : Volume.star A 0 0 w ≤ ENNReal.ofReal T) :
    Summable (fun X => 8^X.card * ‖w X 0‖) ∧ ∑' X, 8^X.card * ‖w X 0‖ ≤ T := by
  obtain ⟨x,hx⟩ := hb.1.1
  let u := fun X => ‖w X 0‖
  have hn : polymerNorm P.L 0 0 (fun X => ENNReal.ofReal |u X|) ≤ ENNReal.ofReal T := by
    refine (polymerNorm_mono_poly (v := fun X => zeroFieldNorm A.S.rg.t (w X)) ?_).trans hc
    exact fun X _ => by rw [show |u X| = ‖w X 0‖ from abs_of_nonneg (norm_nonneg _)]; exact value_le_zero _ _
  have hp (X) (h : u X ≠ 0) : IsPoly P.L 0 X ∧ x ∈ X := by
    constructor
    · exact by_contra fun he => h (by simp [u,hw.1 X he])
    · exact by_contra fun he => h (by simp [u,hw.2.1 X (fun hs => he (hs hx))])
  have hl : 8 ≤ (P.L:ℝ)^5 := (by norm_num : (8:ℝ) ≤ 65536^5).trans
    (pow_le_pow_left₀ (by norm_num) P.large _)
  have h (s : Finset (Finset Blk)) : ∑ X ∈ s, 8^X.card * ‖w X 0‖ ≤ T := by
    let V := insert x ((s.biUnion id).filter (fun y => y.lev = 0))
    have hv : Layer V := fun y hy => (mem_insert.mp hy).elim
      (fun he => he.symm ▸ hb.2 x hx) (fun he => (mem_filter.mp he).2)
    have hs := finite_pinned ht hn hv (fun X he => by_contra fun h => he (hp X h).1.1)
      (mem_insert_self x _)
    simp only [u,abs_norm] at hs
    rw [← sum_filter_of_ne (p := fun X => u X ≠ 0) (by
      intro X _ h h'
      exact h (mul_eq_zero_of_right _ h'))]
    refine le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hl X.card) (norm_nonneg _)) ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun X _ _ => by positivity)) hs
    intro X hX
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(hp X h₂).2⟩
    exact fun y hy => mem_insert_of_mem (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨X,h₁,hy⟩,(hp X h₂).1.2 y hy⟩)
  exact ⟨summable_of_sum_le (fun _ => by positivity) h,
    Real.tsum_le_of_sum_le (fun _ => by positivity) h⟩

open Polymer
variable {B' X Y : Finset Blk} {d : ℝ}

lemma hole_weight (a b : ℕ) (d : ℝ) :
    (2:ℝ)^(a+b) * (2:ℝ)^(-(d-2*a-2*b)) = 2^(-d) * (8^a*8^b) := by
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_add,← pow_mul,
    ← Real.rpow_natCast (x := (2:ℝ)) (n := a+b),← Real.rpow_natCast (x := (2:ℝ)) (n := 3*(a+b)),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 1; push_cast; ring

theorem Terminal.two_holes (h : Terminal A g μ C i)
    (hx : IsPoly P.L 0 X) (hy : IsPoly P.L 0 Y)
    (hd : BlockGap X Y (d-2*X.card-2*Y.card)) :
    ‖(if Apart (Tch P.L) Y X then hole A g μ i (Y∪X) else 0) -
      hole A g μ i Y * hole A g μ i X‖ ≤
    (2+|C|) * 2^(-d) * (8^X.card * 8^Y.card) := by
  let t := d-2*X.card-2*Y.card
  rw [mul_assoc,← hole_weight]
  rcases le_or_gt t 0 with ht|ht
  · have h1 : ‖(if Apart (Tch P.L) Y X then hole A g μ i (Y∪X) else 0)‖ ≤
        (2:ℝ)^(X.card+Y.card) := by
      split
      · have hL : Layer (Y∪X) := fun z hz => (mem_union.mp hz).elim (hy.2 z) (hx.2 z)
        exact (h.bound _ hL).trans (pow_le_pow_right₀ one_le_two
          ((card_union_le Y X).trans_eq (Nat.add_comm ..)))
      rw [norm_zero]; positivity
    have h2 : ‖hole A g μ i Y * hole A g μ i X‖ ≤ (2:ℝ)^(X.card+Y.card) := by
      rw [norm_mul,Nat.add_comm,pow_add]
      exact mul_le_mul (h.bound _ hy.2) (h.bound _ hx.2) (norm_nonneg _) (by positivity)
    refine (norm_sub_le ..).trans ((add_le_add h1 h2).trans ?_)
    rw [← two_mul]
    exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _))
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow one_le_two (neg_nonneg.mpr ht)))
        (by positivity) (by positivity)
  have hp := apart_gap P.odd.pos hx.2 hy.2 ht hd
  have he : Disjoint X Y := disjoint_left.mpr fun x hx hy => hp x hx x hy (tch_refl P.odd.pos x)
  rw [if_pos (show Apart (Tch P.L) Y X from fun y hy x hx he => hp x hx y hy (tch_symm he)),union_comm,mul_comm (hole A g μ i Y)]
  refine (h.pair X Y hx.2 hy.2 he t (.inr ⟨ht.le,hd⟩)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_two))
    (by positivity)

lemma tsum_error {ι : Type*} {a b : ι → ℂ} {u : ι → ℝ}
    (ha : Summable a) (hu : Summable u) (hb : ∀ i, ‖b i - a i‖ ≤ u i) :
    ‖(∑' i, b i) - ∑' i, a i‖ ≤ ∑' i, u i := by
  have he := hu.of_norm_bounded hb
  have hs : Summable b := by simpa using he.add ha
  rw [← hs.tsum_sub ha]
  exact (norm_tsum_le_tsum_norm he.norm).trans (he.norm.tsum_le_tsum hb hu)

variable {v : Data A}
theorem Terminal.separate_error (h : Terminal A g μ C i)
    (hb : IsPoly P.L 0 B) (hb' : IsPoly P.L 0 B') (hd : BlockGap B B' d)
    (hw : AtMark A 0 B w) (hv : AtMark A 0 B' v) (ht : 0 ≤ T) (hr : 0 ≤ R)
    (hw' : Volume.star A 0 0 w ≤ ENNReal.ofReal T)
    (hv' : Volume.star A 0 0 v ≤ ENNReal.ofReal R) :
    ‖separate A g μ i w v - terminal A g μ i v * terminal A g μ i w‖ ≤
      (2+|C|) * 2^(-d) * T * R := by
  let H := (2+|C|) * (2:ℝ)^(-d)
  let F := fun X => 8^X.card * ‖w X 0‖
  let G := fun Y => 8^Y.card * ‖v Y 0‖
  let a := fun Y => v Y 0 * hole A g μ i Y
  let b := fun X => w X 0 * hole A g μ i X
  let U := fun Y X => if Apart (Tch P.L) Y X then v Y 0 * w X 0 * hole A g μ i (Y∪X) else 0
  have hp : 0 ≤ H := by unfold H; positivity
  have ha : Summable a := (h.evaluate hb' hv hr hv').1
  have hh : Summable b := (h.evaluate hb hw ht hw').1
  obtain ⟨hF,hT⟩ := pinned_eight hb hw ht hw'
  obtain ⟨hG,hR⟩ := pinned_eight hb' hv hr hv'
  have h1 (Y X) : ‖U Y X - a Y * b X‖ ≤ H * F X * G Y := by
    by_cases hu : w X 0 = 0
    · simp [U,b,F,hu]
    by_cases hy : v Y 0 = 0
    · simp [U,a,G,hy]
    have hX : IsPoly P.L 0 X := by_contra fun hn => hu (hw.1 _ hn _)
    have hY : IsPoly P.L 0 Y := by_contra fun hn => hy (hv.1 _ hn _)
    have ex : B ⊆ X := by_contra fun hn => hu (hw.2.1 _ hn _)
    have ey : B' ⊆ Y := by_contra fun hn => hy (hv.2.1 _ hn _)
    have he := h.two_holes hX hY (gap_polymer P.odd.pos hX hY hb.1.1 hb'.1.1 ex ey hd)
    have eq : U Y X - a Y * b X = (v Y 0 * w X 0) *
        ((if Apart (Tch P.L) Y X then hole A g μ i (Y∪X) else 0) -
          hole A g μ i Y * hole A g μ i X) := by
      unfold U a b; split <;> ring
    rw [eq,norm_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by unfold H F G; ring)
  have h2 (Y) : ‖(∑' X, U Y X) - a Y * (∑' X, b X)‖ ≤ H*T * G Y := by
    rw [← tsum_mul_left]
    refine (tsum_error (hh.mul_left (a Y)) ((hF.mul_left H).mul_right (G Y)) (h1 Y)).trans ?_
    rw [tsum_mul_right,tsum_mul_left]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hp)
      (show 0 ≤ G Y by unfold G; positivity)
  change ‖(∑' Y, ∑' X, U Y X) - (∑' Y, a Y)*(∑' X, b X)‖ ≤ _
  rw [← tsum_mul_right]
  refine (tsum_error (ha.mul_right (∑' X, b X)) (hG.mul_left (H*T)) h2).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ H*T)

end
end ConformalPhi4.Limit
