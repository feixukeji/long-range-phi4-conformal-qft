import ConformalPhi4.Limit.FullSpace

/-! 固定两截断时把全部步数放到带源传递中，初始不作移位。
源锚与远处单块锚的距离在每一步用 3L 吸收粗化误差。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Polymer Classical
open ConformalPhi4.Lattice
variable {L i M r : ℕ} {B C X Y : Finset Blk} {d : ℝ}

lemma apart_gap (hL : 1 ≤ L) (hb : Layer B) (hc : Layer C)
    (hd : 0 < d) (h : BlockGap B C d) : Apart (Tch L) B C := by
  intro x hx y hy he
  obtain ⟨k,hk⟩ := h x hx y hy
  have h₁ : x = ⟨0,x.pos⟩ := Blk.ext (hb x hx) rfl
  have h₂ : y = ⟨0,y.pos⟩ := Blk.ext (hc y hy) rfl
  rw [h₁,h₂] at he
  have h' : |(x.pos k:ℝ) - y.pos k| ≤ 1 := by exact_mod_cast (tch_same hL 0 _ _).mp he k
  linarith

lemma cover_gap (ho : Odd L) (hd : 1 ≤ d) (h : BlockGap B C ((3*L:ℝ)*d)) :
    BlockGap (cover L B) (cover L C) d := by
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨k,hk⟩ := h x hx y hy
  have hl : (0:ℝ) < L := by exact_mod_cast ho.pos
  have h₁ (z : Blk) : 2 * |(z.pos k:ℝ) - L * (par L z.pos k:ℝ)| ≤ L-1 := by
    exact_mod_cast par_bound ho (z.pos k)
  refine ⟨k,?_⟩
  change d+1 ≤ |(par L x.pos k:ℝ) - par L y.pos k|
  apply le_of_mul_le_mul_left _ hl
  rw [mul_add,mul_one,← abs_of_pos hl,← abs_mul,mul_sub,abs_of_pos hl]
  have h₂ := abs_sub_le (x.pos k:ℝ) (L*(par L x.pos k:ℝ)) (y.pos k:ℝ)
  have h₃ := abs_sub_le (L*(par L x.pos k:ℝ)) (L*(par L y.pos k:ℝ)) (y.pos k:ℝ)
  have h₄ := h₁ y
  rw [abs_sub_comm] at h₄
  linarith only [h₁ x,h₄,h₂,h₃,hk,mul_le_mul_of_nonneg_left hd hl.le]

lemma region_gap (ho : Odd L) (hd : 1 ≤ d) (h : BlockGap B C ((3*L:ℝ)^M * d)) (hi : i ≤ M) :
    BlockGap (regionAt L B i) (regionAt L C i) ((3*L:ℝ)^(M-i)*d) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have hu := ih (by omega)
    rw [show M-i = M-(i+1)+1 by omega,pow_succ',mul_assoc] at hu
    have hl : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
    have hv := cover_gap ho (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hd) hu
    rw [regionAt_succ,regionAt_succ]
    intro u hu v hv'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv'
    exact hv x hx y hy

lemma gap_weaken {a b : ℝ} (h : BlockGap B C b) (ha : a ≤ b) : BlockGap B C a := by
  intro x hx y hy
  obtain ⟨k,hk⟩ := h x hx y hy
  exact ⟨k,(add_le_add_left ha _).trans hk⟩

lemma region_separation (ho : Odd L) (h : BlockGap B C ((3*L:ℝ)^M * d))
    (hd : 1 ≤ d) (hi : i ≤ M) :
    BlockGap (regionAt L B i) (regionAt L C i) d :=
  by
    have hl : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
    exact gap_weaken (region_gap ho hd h hi) (le_mul_of_one_le_left (zero_le_one.trans hd)
      (one_le_pow₀ (by linarith)))

lemma region_cover_gap (ho : Odd L) (h : BlockGap B C ((3*L:ℝ)^M * d))
    (hd : 1 ≤ d) (hi : i < M) :
    BlockGap (cover L (regionAt L B i)) (cover L (regionAt L C i)) d := by
  refine cover_gap ho hd (gap_weaken (region_gap ho hd h hi.le) ?_)
  have hl : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by omega)) (zero_le_one.trans hd)

lemma gap_polymer (hL : 1 ≤ L) (hp : IsPoly L 0 X) (hq : IsPoly L 0 Y)
    (hb : B.Nonempty) (hc : C.Nonempty) (hbx : B ⊆ X) (hcy : C ⊆ Y) (hg : BlockGap B C d) :
    BlockGap X Y (d - 2*X.card - 2*Y.card) := by
  obtain ⟨u,hu⟩ := hb
  obtain ⟨v,hv⟩ := hc
  obtain ⟨k,hk⟩ := hg u hu v hv
  intro x hx y hy
  refine ⟨k,?_⟩
  linarith only [hk,polymer_diameter hL hp (hbx hu) hx k,polymer_diameter hL hq hy (hcy hv) k,
    abs_sub_le (u.pos k:ℝ) (x.pos k) (v.pos k),abs_sub_le (x.pos k:ℝ) (y.pos k) (v.pos k)]

lemma distant_block (r : ℕ) (x : E3) :
    BlockGap (blocks r) {Volume.block 0 (nearest (euclid x))} (‖x‖-r-2) := by
  intro u hu v hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  obtain rfl := mem_singleton.mp hv
  by_contra! h
  have h' (i) : |x i| ≤ ‖x‖-1/2 := by
    have hn : |x i - (nearest (euclid x) i:ℝ)| ≤ 1/2 := nearest_bound _ _
    have hb : |(z i:ℝ)| ≤ r := by exact_mod_cast mem_blocks.mp (mem_image_of_mem _ hz) i
    have hh : |(z i:ℝ) - nearest (euclid x) i| < ‖x‖-r-2+1 := h i
    rw [abs_le] at hn hb ⊢
    rw [abs_lt] at hh
    constructor <;> linarith
  have ht := (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (h' 0))).mpr
    (show ∀ i, ‖x i‖ ≤ ‖x‖-1/2 from h')
  linarith

end
end ConformalPhi4.Limit
