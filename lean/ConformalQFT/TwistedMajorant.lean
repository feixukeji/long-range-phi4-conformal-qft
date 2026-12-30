import ConformalQFT.TwistedPay
import ConformalPhi4.WardInitialRegion

/-! A volume-independent comparison sequence for a marked observable.
After the support reaches the central block the second coordinate
decreases geometrically. Its series bounds all future scalar changes. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (regionAt nextRegion block)
open DCutoff.Dynamics
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5900
set_option Elab.async false

variable {L : ℕ} {D : Finset Blk} {T A M b : ℝ}

lemma region_poly (ho : Odd L) (hd : IsPoly L 0 D) (i : ℕ) : IsPoly L 0 (regionAt L D i) := by
  induction i with
  | zero => exact hd
  | succ i ih =>
    rw [Volume.regionAt_succ]
    exact isPoly_blockAtLayer ho.pos (Volume.cover_poly ho ih)

lemma region_card (L : ℕ) (D : Finset Blk) (i : ℕ) : (regionAt L D i).card ≤ D.card := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Volume.regionAt_succ,nextRegion,Volume.cover]
    exact card_image_le.trans (card_image_le.trans ih)

lemma central (ho : Odd L) (hl : 3 ≤ L) (hd : IsPoly L 0 D) :
    ∀ᶠ i : ℕ in atTop, regionAt L D i = center := by
  obtain ⟨r,hr⟩ := (Volume.window_eventually hd.2).exists
  have hc : D ⊆ EndPoint.blocks r := hr
  have he (i) : regionAt L D i ⊆ EndPoint.blocks (r-i) := by
    induction i with
    | zero => exact hc
    | succ i ih =>
      rw [Volume.regionAt_succ,← Nat.sub_sub]
      exact (image_mono (blockAtLayer 0) (image_mono (up (L := L)) ih)).trans (Initial.next_blocks ho hl _)
  have hz : EndPoint.blocks 0 = center := by
    have h : Tiling.box (0:Site) 0 = {0} := by ext x; simp [Tiling.mem_box,funext_iff]
    rw [EndPoint.blocks,h,image_singleton]
    rfl
  filter_upwards [eventually_ge_atTop r] with i hi
  have h := he i
  rw [Nat.sub_eq_zero_of_le hi,hz,center] at h
  exact (subset_singleton_iff.mp h).resolve_left (region_poly ho hd i).1.1.ne_empty

def massAt (M : ℝ) (i : ℕ) := (1/2:ℝ)^i * M

lemma mass_le (hm : 0 ≤ M) (i : ℕ) : massAt M i ≤ M :=
  mul_le_of_le_one_left hm (pow_le_one₀ (by norm_num) (by norm_num))

lemma mass_nn (hm : 0 ≤ M) (i : ℕ) : 0 ≤ massAt M i := by unfold massAt; positivity

lemma source_at {j : Sm → ℝ} (hj : Atomic D j M) (ho : Odd L) (hl : 65536 ≤ L)
    {ε : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (i : ℕ) :
    Atomic (regionAt L D i) (source L ε j i) (massAt M i) := by
  have h₁ : 4 ≤ (L:ℝ) := by exact_mod_cast (show 4 ≤ L by omega)
  have h₂ : (L:ℝ)^(-scalingDimension ε) ≤ 1/2 := by
    rw [Real.rpow_neg (by positivity),one_div]
    refine inv_anti₀ (by norm_num) ?_
    refine le_trans (b := (4:ℝ)^(1/2:ℝ)) ?_ ?_
    · rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 4)
      (by unfold scalingDimension; linarith [he.2] : 1/2 ≤ scalingDimension ε) |>.trans
      (Real.rpow_le_rpow (by norm_num) h₁ (by unfold scalingDimension; linarith [he.2]))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ i) hj.nonneg
  obtain ⟨I,_,x,w,hx,hw,hw'⟩ := hj.iterate ho ε i
  exact ⟨I,inferInstance,x,w,hx,hw.trans h,hw'⟩

def major (L : ℕ) (D : Finset Blk) (T A M b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,b)
  | i+1 =>
    let p := major L D T A M b i
    (p.1+p.2,bill (regionAt L D i) T A (price L D.card) (massAt M i) p.2 p.1)

lemma major_pos (hl : 1 ≤ L) (ht : 0 < T) (ha : 0 ≤ A) (hm : 0 ≤ M) (hb : 0 < b) (i : ℕ) :
    0 ≤ (major L D T A M b i).1 ∧ 0 < (major L D T A M b i).2 := by
  induction i with
  | zero => exact ⟨le_rfl,hb⟩
  | succ i ih =>
    exact ⟨add_nonneg ih.1 ih.2.le,bill_pos ht ha (price_pos hl _).le (mass_nn hm _) ih.2 ih.1⟩

lemma major_sum (L : ℕ) (D : Finset Blk) (T A M b : ℝ) (i : ℕ) :
    (major L D T A M b i).1 = ∑ n ∈ range i, (major L D T A M b n).2 := by
  induction i with
  | zero => simp [major]
  | succ i ih => rw [sum_range_succ,← ih,major]

lemma summable_major (ho : Odd L) (hl : 3 ≤ L) (hd : IsPoly L 0 D)
    (ht : 0 < T) (ha : 0 ≤ A) (hm : 0 ≤ M) (hb : 0 < b) :
    Summable (fun i => (major L D T A M b i).2) := by
  let P := major L D T A M b
  let Q := 2*T*A + T*A*price L D.card
  have h₀ (i) : 0 ≤ (P i).1 ∧ 0 < (P i).2 := major_pos ho.pos ht ha hm hb i
  have hQ : 0 ≤ Q := by have := price_pos ho.pos D.card; unfold Q; positivity
  have hv : Tendsto (fun i => Q * massAt M i) atTop (𝓝 0) := by
    simpa only [massAt,zero_mul,mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_const M).const_mul Q
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((central ho hl hd).and
    (hv.eventually_le_const (by norm_num : (0:ℝ) < 1/16)))
  let B := 2*(P n).1+4*(P n).2
  have hB : 0 ≤ B := by have := (h₀ n).1; have := (h₀ n).2; unfold B; positivity
  have hu (i : ℕ) : (P (n+i)).1 ≤ B*(1-(1/2:ℝ)^i/2) ∧
      (P (n+i)).2 ≤ B*((1/2:ℝ)^i/4) := by
    induction i with
    | zero =>
      rw [Nat.add_zero,pow_zero]
      unfold B; constructor <;> linarith [(h₀ n).1,(h₀ n).2]
    | succ i ih =>
      have h1 := hn (n+i) (Nat.le_add_right ..)
      have h2 : (P (n+i)).2 + (P (n+i)).1 ≤ B := by
        linarith only [ih.1,ih.2,show 0 ≤ B*(1/2:ℝ)^i by positivity]
      have h3 : Q*massAt M (n+i) ≤ 1/16*(1/2:ℝ)^i := by
        rw [massAt,pow_add,show Q*((1/2:ℝ)^n*(1/2:ℝ)^i*M) =
          Q*massAt M n*(1/2:ℝ)^i by unfold massAt; ring]
        exact mul_le_mul_of_nonneg_right (hn n le_rfl).2 (by positivity)
      have h4 := mul_le_mul h3 h2 (add_nonneg (h₀ (n+i)).2.le (h₀ (n+i)).1) (by positivity)
      rw [Nat.add_succ,pow_succ]
      change (P (n+i)).1 + (P (n+i)).2 ≤ _ ∧
        bill (regionAt L D (n+i)) T A (price L D.card) (massAt M (n+i))
          (P (n+i)).2 (P (n+i)).1 ≤ _
      rw [bill,if_pos h1.1]
      unfold Q at h4
      constructor <;> linarith only [ih.1,ih.2,h4]
  rw [← summable_nat_add_iff n]
  refine Summable.of_nonneg_of_le (fun i => (h₀ _).2.le) ?_
    (((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).div_const 4).mul_left B)
  intro i
  rw [Nat.add_comm i n]
  exact (hu i).2

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
