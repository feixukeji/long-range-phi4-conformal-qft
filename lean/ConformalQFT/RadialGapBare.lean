import ConformalQFT.RadialGapSeparated

/-! Uniform centered representatives of products of fields. The minimal
separation is measured before the dilation. No lower bound on the distance
between distinct labels is required when there is just one label. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Point (Leaf Paths fund scalePrice Follows)
open Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k r : ℕ} {δ K : ℝ}

local notation "Δ" => scalingDimension ε
local notation "M" => scalePrice P C ε K

def bare (_A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : Fin r → R3) : Cylinder :=
  fun c _ φ => (Point.fields (scalingDimension ε) ((P.L:ℝ)^n) x φ : ℂ) *
    (Real.exp (-D.V (scalingDimension ε) g m c φ) : ℂ)

def Inside (δ : ℝ) (x : Fin r → R3) :=
  (∀ i, ‖x i‖ < 1/8) ∧ ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖

lemma primary (V : Paths F K) (d : Limit.PointCase F U ν) [NeZero P.L]
    (y : Blk) (x : Flow.E3) (hy : y.lev = 0) (hx : x ∈ cube y.pos) :
    ∃ p : Leaf A g m 0 (fund P Δ M 0),
      Follows (V.run y x hy hx) p ∧ p.clean.seq = Point.oneSeed A g m y x := by
  let v := V.run y x hy hx
  let u := v.site 0
  let z : Packet A := ⟨y,hy,u.mark,_,Point.seed_before d hy u.mark⟩
  have hb : Frame.wickPrice P ε .linear ≤ fund P Δ M 0 := by
    rw [fund,pow_zero,mul_one]
    exact V.wick.trans ((le_mul_of_one_le_left V.pos.le one_le_two).trans V.lower)
  let p : Leaf A g m 0 (fund P Δ M 0) :=
    Leaf.start 0 (p := z) u.real ((linear_spare F u).mono hb) u.odd
  refine ⟨p,⟨rfl,?_⟩,?_⟩
  · rw [v.initial,MovingState.start_val]; rfl
  change Point.seed A y u.mark.val = _
  rw [u.value]
  rfl

lemma single_pin (F : Dynamics.Frame A g m C B) (x : Fin r → R3) (i : Fin r) :
    ∃ u : Family A, PinnedAt A (Point.tile x i) {Point.tile x i} u ∧
      values u = A.wickData g m 0 (Point.tile x i) (Point.cubes x i) .linear ∧
      ∀ φ, Limit.observable A g m {Point.tile x i} (values u) φ =
        ((φ : Flow.E3 → ℝ) (Point.cubes x i) : ℂ) := by
  let y := Point.tile x i
  obtain ⟨z⟩ := linear_site F (y := y) rfl (Point.tile_mem x i) 0
  let v : EndPoint.RealAt A y := ⟨z.mark,z.real⟩
  let b : ↥({i} : Finset (Fin r)) → ↥({y} : Finset Blk) := fun _ => ⟨y,mem_singleton_self _⟩
  have he : v.val.val = Point.rawBlock A g m {y} (Point.cubes x) b :=
    z.value.trans (Point.rawBlock_one A g m _ i y b).symm
  have hv : values (A.representative v.val) = v.val.val := rep_eq _
  refine ⟨_,Point.cluster_pinned (Wick.single_poly _ rfl) (mem_singleton_self _) he,
    hv.trans z.value,fun φ => ?_⟩
  have hx (j : ↥({i} : Finset (Fin r))) : Point.cubes x j ∈ cube (b j).val.pos := by
    change Point.cubes x j ∈ cube y.pos
    rw [mem_singleton.mp j.property]
    exact Point.tile_mem x i
  rw [hv,he,Point.cluster_read A g m _ b hx,prod_singleton]

variable [NeZero P.L]

lemma starters (F : Dynamics.Frame A g m C B) (x : Fin r → R3)
    (h : ∀ i j, i ≠ j → 4 < ‖x i - x j‖) :
    Same (many A g m 0 univ (fun i => Point.oneSeed A g m (Point.tile x i) (Point.cubes x i)))
      (fun c _ φ => (Limit.productAt (Point.cubes x) φ : ℂ) * bulkF A g m 0 c φ) := by
  choose u hu hv ho using single_pin F x
  have ha (i) (_ : i ∈ univ) (j) (_ : j ∈ univ) (hne : i ≠ j) :
      Polymer.Apart (Tch P.L) {Point.tile x i} {Point.tile x j} :=
    fun a ha b hb ht => (h i j hne).not_ge (Point.touching_points P.odd.pos hne.symm
      (.inr fun h => h _ ha _ hb ht))
  have hs := densityMany_bare (s := univ) (fun i _ => hu i) ha g m
  have ht : Tendsto (fun c : ℕ => c - 3) atTop atTop := tendsto_atTop_mono
    (fun c => le_rfl) (tendsto_sub_atTop_nat 3)
  filter_upwards [ht.eventually hs,eventually_ge_atTop 3] with c hc hc' _
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, c = q+3 := ⟨c-3,by omega⟩
  rw [Nat.add_sub_cancel] at hc
  intro φ hp
  have he : (fun i => Point.oneSeed A g m (Point.tile x i) (Point.cubes x i)) =
      (fun i => Point.seed A (Point.tile x i) (values (u i))) := by
    funext i
    rw [hv]; rfl
  rw [he]
  refine (hc φ hp).trans ?_
  simp only [ho,Limit.productAt,Complex.ofReal_prod]

def bareCost (U : PairPlan P) (C e K δ : ℝ) (r : ℕ) :=
  (1 + ∑' j, billAt U C e δ r j) * (scalePrice P C e K)^r

omit [NeZero P.L] in
lemma bareCost_pos (V : Paths F K) (U : PairPlan P) (δ : ℝ) (r : ℕ) :
    0 < bareCost U C ε K δ r :=
  mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg (bill_nn A U C δ r)))
    (pow_pos V.price_pos r)

omit [NeZero P.L] in
lemma normalize_fund (P : Plan N) (e b : ℝ) (n r : ℕ) :
    Point.normalization P e n r * fund P (scalingDimension e) b n ^ r = b^r := by
  have hL := zero_lt_one.trans P.L1
  rw [Point.normalization, fund, ← mul_pow, ← Real.rpow_natCast_mul hL.le,
    ← Real.rpow_mul_natCast hL.le,neg_mul,mul_comm (scalingDimension e),
    Real.rpow_neg hL.le]
  have := Real.rpow_pos_of_pos hL ((n:ℝ)*scalingDimension e)
  field_simp

theorem bare_carried (d : Limit.PointCase F U ν) (V : Paths F K) (hδ : 0 < δ)
    (hn : 0 < r) (n k : ℕ) (hscale : 4 < δ * (P.L:ℝ)^n)
    {x : Fin r → R3} (hx : Inside δ x) :
    Carried F 0 n k (bare A g m n x) (bareCost U C ε K δ r) := by
  let z := fun i => (P.L:ℝ)^n • x i
  let L := (P.L:ℝ)^n
  have hL : 0 < L := pow_pos (zero_lt_one.trans P.L1) _
  have hc (i) : 2 * ‖euclid (Point.cubes z i)‖ < (P.L:ℝ)^(0+n) := by
    rw [Nat.zero_add]
    change 2 * ‖L • x i‖ < L
    rw [norm_smul_of_nonneg hL.le,mul_left_comm]
    exact mul_lt_of_lt_one_right hL (by linarith [hx.1 i])
  have hs (i j) (hij : i ≠ j) : δ * (P.L:ℝ)^(0+n) ≤ ‖z i - z j‖ := by
    rw [Nat.zero_add]
    unfold z
    rw [← smul_sub,norm_smul_of_nonneg hL.le,mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hx.2 i j hij) hL.le
  choose p hp hq using fun i => primary V d (Point.tile z i) (Point.cubes z i) rfl (Point.tile_mem z i)
  have h := carry_path d V k hn _ _ (fun _ => rfl) (Point.tile_mem z) hc hs p hp
  rw [Nat.zero_add,many_eq A g m 0 (u := clean p) (v := fun i =>
    Point.oneSeed A g m (Point.tile z i) (Point.cubes z i)) (fun i _ => hq i)] at h
  have hh := h.congr (starters F z fun i j hij =>
    hscale.trans_le (by simpa only [Nat.zero_add] using hs i j hij))
  let a := Point.normalization P ε n r
  have ha : 0 ≤ a := by unfold a Point.normalization; positivity
  refine ((hh.mul d a).congr ?_).mono ?_
  · filter_upwards with c _ φ _
    change a • ((Limit.productAt (Point.cubes z) φ : ℂ) * bulkF A g m 0 c φ) = _
    have he : Point.fields Δ L x φ = a * Limit.productAt (Point.cubes z) φ := by
      rw [Point.fields,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]; rfl
    rw [Complex.real_smul,bulkF_zero,bare,he,Complex.ofReal_mul,mul_assoc]
  rw [abs_of_nonneg ha,mul_left_comm a,show a * fund P Δ M n ^ r = M^r from normalize_fund ..]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    ((bills_summable U C ε hδ r).sum_le_tsum _ fun j _ => bill_nn A U C δ r j))
    (pow_nonneg V.price_pos.le _)

end
end ConformalQFT.Radial.Mark
