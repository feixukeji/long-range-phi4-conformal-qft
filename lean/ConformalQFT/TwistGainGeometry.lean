import ConformalQFT.TwistGainScale

/-! The fine walk is lifted relative to a visit to zero. This also
handles negative neighbours represented near the opposite face. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Cluster
open Volume (Adj parent reduce children)
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance high] siteEq

variable {a L : ℕ} [NeZero a] [NeZero L] {Y : Finset (Volume.Site (a*L))}

def parents (a L : ℕ) (Y : Finset (Volume.Site (a*L))) := Y.image (parent a L)

lemma subset_children (Y : Finset (Volume.Site (a*L))) :
    Y ⊆ children L (parents a L Y) :=
  fun _ hy => Volume.mem_child_chart.mpr (mem_image_of_mem _ hy)

lemma central (hl : 180 ≤ L) (hc : Conn Adj Y) (h0 : 0 ∈ Y) (hs : Y.card ≤ 8) :
    parents a L Y = {0} := by
  obtain ⟨l,hchain,hlY,hn⟩ := Walk.exists_walk (fun _ _ => Volume.adj_symm) hc
  obtain ⟨u,hu,rfl⟩ := Volume.lift_walk l hchain
  rw [List.length_map] at hn
  obtain ⟨v,hv,hv0⟩ := List.mem_map.mp ((hlY 0).mpr h0)
  have hp (i) (hi : i ∈ Y) : parent a L i = 0 := by
    obtain ⟨w,hw,hw'⟩ := List.mem_map.mp ((hlY i).mpr hi)
    have he : reduce (a*L) (w-v) = i := by
      rw [show reduce (a*L) (w-v) = reduce (a*L) w - reduce (a*L) v by
        funext j; exact Int.cast_sub _ _,hw',hv0,sub_zero]
    have hpar : ConformalPhi4.Lattice.par L (w-v) = 0 := by
      funext j
      have h := abs_le.mp (ConformalPhi4.Lattice.chain_near u hu w hw v hv j)
      change (w j - v j + (L:ℤ)/2)/L = 0
      exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [← he,Volume.parent_reduce,hpar]
    funext j
    simp [reduce]
  ext i
  rw [parents,mem_image,mem_singleton]
  exact ⟨fun ⟨j,hj,he⟩ => he.symm.trans (hp j hj),fun he => ⟨0,h0,(hp 0 h0).trans he.symm⟩⟩

lemma collapse (hl : 180 ≤ L) (hc : Conn Adj Y) (h0 : 0 ∈ Y) (hs : Y.card ≠ 1) :
    9*(parents a L Y).card ≤ 8*Y.card := by
  by_cases h : Y.card ≤ 8
  · have hn := card_pos.mpr (show Y.Nonempty from ⟨0,h0⟩)
    rw [central hl hc h0 h,card_singleton]
    omega
  exact Volume.parent_shrink hl hc (by omega)

def pay (L s t : ℕ) (w : ℝ) := (((L:ℝ)^5)^s * w / 8) / ((L:ℝ)^5)^t

lemma pay_nn (L s t : ℕ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ pay L s t w := by
  unfold pay
  positivity

omit [NeZero L] in
lemma pay_single (hl : 0 < L) (w : ℝ) : pay L 1 1 w = w/8 := by
  unfold pay
  field_simp

omit [NeZero L] in
lemma pay_gap (hl : 0 < L) (hb : 8*(16:ℝ)^9 ≤ (L:ℝ)^5)
    {s t : ℕ} (hs : 0 < s) (ht : 9*t ≤ 8*s) {w : ℝ} (hw : 0 ≤ w) :
    16^s*w ≤ pay L s t w := by
  let u := s-t
  have hu : 0 < u := by unfold u; omega
  have he : 8*(16:ℝ)^s ≤ ((L:ℝ)^5)^u := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb u)
    rw [mul_pow,← pow_mul]
    exact mul_le_mul (le_self_pow₀ (by norm_num) hu.ne')
      (pow_le_pow_right₀ (by norm_num) (by unfold u; omega)) (by positivity) (by positivity)
  rw [pay,le_div_iff₀ (by positivity),le_div_iff₀ (by norm_num)]
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ ((L:ℝ)^5)^t*w by positivity)
  rw [← mul_assoc,← mul_assoc,← pow_add,show u+t=s by unfold u; omega] at hh
  linarith only [hh]

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
