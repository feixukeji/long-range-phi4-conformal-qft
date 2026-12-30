import ConformalPhi4.BMS.CubeSobolev
import ConformalPhi4.BMSEstimates
import ConformalPhi4.WardTraceTaylor

/-! 附录 A，B2 的两个点值估计。

涨落场用 `α^(1/2)` 缩放。对小连通集上的场，用 `d^(1/4)` 缩放，
从余集内的一个点沿接触块传递零阶迹的界。正阶迹由 `cube_sobolev`
直接控制，只需梯度能量。最后统一用指数级数控制 `0 ≤ j ≤ n` 的幂。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal Convolution

namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling

namespace PointwiseEstimates
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open Spatial

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

/-! 先将两个问题都化为缩放后的方向范数至多随指数中的非负量线性增长。 -/

def cost (n : ℕ) (A : ℝ) := A ^ n * n.factorial * Real.exp 1

lemma cost_pos (n : ℕ) {A : ℝ} (hA : 1 ≤ A) : 0 < cost n A := by
  have := zero_lt_one.trans_le hA
  unfold cost
  positivity

lemma absorb {n j : ℕ} {A E a p u : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E)
    (ha : 0 < a) (hu : 0 ≤ u) (hj : j ≤ n)
    (h : a ^ (1 / p) * u ≤ A * (1 + E)) :
    u ^ j ≤ cost n A * a ^ (-(j : ℝ) / p) * Real.exp E := by
  have hh : (a ^ (1 / p) * u) ^ j ≤ cost n A * Real.exp E := by
    have h₁ : 1 ≤ A * (1 + E) := one_le_mul_of_one_le_of_one_le hA (by linarith)
    refine ((pow_le_pow_left₀ (by positivity) h j).trans (pow_le_pow_right₀ h₁ hj)).trans ?_
    have h₂ := Real.pow_div_factorial_le_exp (1 + E) (by linarith) n
    rw [div_le_iff₀ (by positivity),Real.exp_add] at h₂
    rw [mul_pow,cost]
    have h₃ := zero_lt_one.trans_le hA
    exact (mul_le_mul_of_nonneg_left h₂ (pow_nonneg h₃.le n)).trans_eq (by ring)
  rw [mul_pow] at hh
  rw [show -(j:ℝ)/p = -(1 / p * j) by ring, Real.rpow_neg ha.le,
    Real.rpow_mul_natCast ha.le, mul_right_comm, ← div_eq_mul_inv,
    le_div_iff₀' (by positivity)]
  exact hh

lemma scaled_norm_le (φ : Field σ hσ X) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (h : ∀ (x : X) (a : Low) (y : E3), y ∈ cube x.val.pos →
      r * |fieldTrace φ x a y| ≤ B) :
    r * directionNorm σ hσ X φ ≤ B := by
  rw [← le_div_iff₀' hr]
  have hb : 0 ≤ B / r := by positivity
  apply Seminorm.finset_sup_apply_le hb
  rintro ⟨x,a⟩ _
  apply (ContinuousMap.norm_le _ hb).mpr
  intro y
  exact (le_div_iff₀' hr).mpr (h x a y y.property)

lemma linearize (u : ℝ) : u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]

lemma quadratic {C G m κ α u : ℝ} (hC : 0 < C) (hG : 0 ≤ G) (hm : 0 ≤ m)
    (ha : 0 < α) (hak : α ≤ κ) (hu : u ^ 2 ≤ C * (m + G)) :
    α ^ (1/2 : ℝ) * u ≤ (1 + C) * (1 + (κ * G + α * m)) := by
  refine (linearize _).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast ha.le,
    show (1/2:ℝ) * (↑(2:ℕ)) = 1 by norm_num,Real.rpow_one]
  have hk := ha.trans_le hak
  calc
    _ ≤ 1 + C * (α * m + κ * G) := by
      have h₁ := mul_le_mul_of_nonneg_left hu ha.le
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hak hG) hC.le
      linarith
    _ ≤ _ := by linarith [mul_nonneg hk.le hG,mul_nonneg ha.le hm]

end
end PointwiseEstimates

open PointwiseEstimates CubeSobolev in
/-- 附录 A，B2(i)。块集可以为空，也不要求各块同层。 -/
theorem pointwise_fluctuation_bound (n σ : ℕ) (hs : 4 ≤ σ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {κ α : ℝ}, 0 < α → α ≤ κ →
    ∀ {X : Finset Blk} (ζ : Field σ ((by decide : 2 ≤ 4).trans hs) X) (j : ℕ), j ≤ n →
      directionNorm σ _ X ζ ^ j ≤ K₀ * α ^ (-(j : ℝ) / 2) * fluctReg κ α ζ := by
  obtain ⟨C,hC,h⟩ := cube_sobolev σ hs
  have hA : 1 ≤ 1 + C := by linarith
  refine ⟨cost n (1 + C),cost_pos n hA,?_⟩
  intro κ α ha hak X ζ j hj
  have hg := gradient_nn ζ
  have hm := mass_nn ζ
  have hk := ha.trans_le hak
  have he : 0 ≤ κ * gradientEnergy ζ + α * massEnergy ζ := by positivity
  rw [fluctReg,largeReg,← Real.exp_add]
  refine absorb hA he ha (apply_nonneg _ _) hj (scaled_norm_le ζ (by positivity)
    (by positivity) (fun x a y hy => ?_))
  refine quadratic hC hg hm ha hak ((h ζ x a y hy).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add_left (by split <;> simp [hm]) _) hC.le

namespace PointwiseEstimates
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open Spatial

variable {σ L i : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {B : ℝ}

/-! 在闭块上只用一阶迹的界估计振幅。先对内点磨光，再由连续性传到边界。 -/

def PositiveBound (φ : Field σ hσ X) (B : ℝ) : Prop :=
  ∀ (x : X) (a : Low), a.val ≠ 0 → ∀ y ∈ cube x.val.pos, |fieldTrace φ x a y| ≤ B

variable {φ : Field σ hσ X}

lemma smooth_first_le (hB : 0 ≤ B) (h : PositiveBound φ B) (x : X)
    {r : ℝ} (hr : 0 < r) (j : Fin 3) (z : E3) :
    |(smooth φ x hr (first j) : E3 → ℝ) z| ≤ B := by
  have hj : (first j).val ≠ 0 := by
    intro he
    have he' := congrFun he j
    simp [first] at he'
  have hl (u : E3) : |loc φ x (first j) u| ≤ B := by
    by_cases hu : u ∈ cb x.val
    · rw [loc,Set.indicator_of_mem hu]
      exact h x _ hj u (cb_sub_cube hu)
    · rw [loc,Set.indicator_of_notMem hu,abs_zero]
      exact hB
  have h₀ (u : E3) : 0 ≤ pmoll r hr u := by
    unfold pmoll prodFun
    exact Finset.prod_nonneg fun _ _ => moll_nonneg _ _ _
  have hi : Integrable (pmoll r hr : E3 → ℝ) volume :=
    (kernel_smooth hr).continuous.integrable_of_hasCompactSupport (kernel_compact hr)
  have hu : (∫ y : E3, pmoll r hr y) = 1 := by
    change (∫ y : E3, ∏ i, moll r hr (y i)) = _
    rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin 3) t => moll r hr t)]
    simp [moll_integral]
  change |∫ t, pmoll r hr t * loc φ x (first j) (z-t)| ≤ B
  have hint : Integrable (fun t => pmoll r hr t * loc φ x (first j) (z-t)) volume :=
    (kernel_compact hr).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (kernel_smooth hr).continuous (loc_int φ x _).locallyIntegrable z
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hint.norm (hi.mul_const B) (fun t => ?_)).trans_eq ?_)
  · rw [norm_mul,Real.norm_of_nonneg (h₀ t),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hl _) (h₀ _)
  · rw [integral_mul_const,hu,one_mul]

lemma cube_change (hB : 0 ≤ B) (h : PositiveBound φ B) (x : X)
    {y z : E3} (hy : y ∈ cube x.val.pos) (hz : z ∈ cube x.val.pos) :
    |fieldTrace φ x (zeroIndex 2) y - fieldTrace φ x (zeroIndex 2) z| ≤ 3 * B := by
  let f := fieldTrace φ x (zeroIndex 2)
  have hc := ((fieldHasTraces φ).1 x (zeroIndex 2)).1
  refine close_pair (l := x.val) (f := fun p => |f p.1 - f p.2|) (g := fun _ => 3 * B)
    (((hc.comp continuousOn_fst (fun _ hp => hp.1)).sub
      (hc.comp continuousOn_snd (fun _ hp => hp.2))).abs) continuousOn_const ?_ hy hz
  intro u hu v hv
  have hd : ‖u-v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    have hu' := mem_cube.mp (cb_sub_cube (cubeInterior_subset_cb _ hu)) j
    have hv' := mem_cube.mp (cb_sub_cube (cubeInterior_subset_cb _ hv)) j
    rw [Real.norm_eq_abs,Pi.sub_apply]
    linarith [abs_sub_le (u j) (x.val.pos j : ℝ) (v j),abs_sub_comm (x.val.pos j : ℝ) (v j)]
  obtain ⟨δ,hδ,hD⟩ := tube hu hv
  refine le_of_tendsto (((smooth_limit φ x hδ (zeroIndex 2) hu).sub
    (smooth_limit φ x hδ (zeroIndex 2) hv)).abs) (Eventually.of_forall fun k => ?_)
  have hs : δ / (k+1:ℝ) ≤ δ := div_le_self hδ.le (by simp)
  refine (grad_lip (convex_segment v u) _ hB ?_
    (right_mem_segment _ _ _) (left_mem_segment _ _ _)).trans
    (mul_le_of_le_one_right (by positivity) hd)
  intro w hw j
  rw [smooth_partial φ x _ (weak_first φ x j) ((Metric.closedBall_subset_closedBall hs).trans (hD w hw))]
  exact smooth_first_le hB h _ _ _ _

/-! 两个接触块在公共点处的迹相同。沿连通集的短行走累加中心值之差。 -/

lemma chain_change (hB : 0 ≤ B) (l : List ℝ) (hl : l.IsChain (fun a b => |a-b| ≤ B)) :
    ∀ a ∈ l, ∀ b ∈ l, |a-b| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih hl.tail
    have head (b : ℝ) (hb : b ∈ l) : |a-b| ≤ (l.length + 1 : ℝ) * B := by
      cases l with
      | nil => simp at hb
      | cons c l =>
        have h₁ : |a-c| ≤ B := (List.isChain_cons_cons.mp hl).1
        have h₂ := ih' c List.mem_cons_self b hb
        linarith [abs_sub_le a c b]
    intro b hb c hc
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    rcases List.mem_cons.mp hb with rfl | hb' <;> rcases List.mem_cons.mp hc with rfl | hc'
    · rw [sub_self,abs_zero]; positivity
    · exact head _ hc'
    · rw [abs_sub_comm]; exact head _ hb'
    · linarith [ih' _ hb' _ hc']

open Classical in
def atCenter (φ : Field σ hσ X) (x : Blk) : ℝ :=
  if hx : x ∈ X then fieldTrace φ ⟨x,hx⟩ (zeroIndex 2) (CubeSobolev.center x) else 0

lemma to_center (hB : 0 ≤ B) (h : PositiveBound φ B) (x : X) {y : E3}
    (hy : y ∈ cube x.val.pos) :
    |fieldTrace φ x (zeroIndex 2) y - atCenter φ x.val| ≤ 3 * B := by
  rw [atCenter,dif_pos x.property]
  exact cube_change hB h x hy (ctr_mem _)

lemma neighbor (hL : 0 < L) (hp : IsPoly L i X) (hB : 0 ≤ B) (h : PositiveBound φ B)
    (x z : X) (ht : Tch L x.val z.val) :
    |atCenter φ x.val - atCenter φ z.val| ≤ 6 * B := by
  have hx : x.val = ⟨i,x.val.pos⟩ := Blk.ext (hp.2 _ x.property) rfl
  have hz : z.val = ⟨i,z.val.pos⟩ := Blk.ext (hp.2 _ z.property) rfl
  rw [hx,hz] at ht
  obtain ⟨w,⟨hw,hw'⟩,_⟩ := mid_pt ((tch_same hL _ _ _).mp ht) (ctr_mem _) (ctr_mem _)
  have h₁ := to_center hB h x hw
  rw [(fieldHasTraces φ).2 x z _ w hw hw',abs_sub_comm] at h₁
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ (to_center hB h z hw')).trans_eq (by ring))

lemma polymer_change (hL : 0 < L) (hp : IsPoly L i X) (h8 : X.card ≤ 8)
    (hB : 0 ≤ B) (h : PositiveBound φ B) (x z : X) {u v : E3}
    (hu : u ∈ cube x.val.pos) (hv : v ∈ cube z.val.pos) :
    |fieldTrace φ x (zeroIndex 2) u - fieldTrace φ z (zeroIndex 2) v| ≤ 96 * B := by
  obtain ⟨l,hl,hm,hn⟩ := Walk.exists_walk (T := Tch L) (fun _ _ => tch_symm) hp.1
  have hc : (l.map (atCenter φ)).IsChain (fun s t => |s-t| ≤ 6*B) := by
    rw [List.isChain_map]
    exact hl.imp_of_mem_imp fun a b ha hb ht =>
      neighbor hL hp hB h ⟨a,(hm _).mp ha⟩ ⟨b,(hm _).mp hb⟩ ht
  have hd := chain_change (by positivity) _ hc _ (List.mem_map_of_mem ((hm _).mpr x.property))
    _ (List.mem_map_of_mem ((hm _).mpr z.property))
  rw [List.length_map] at hd
  have hlen : (l.length : ℝ) ≤ 15 := by exact_mod_cast (by omega : l.length ≤ 15)
  have he := hd.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  have hv' := to_center hB h z hv
  rw [abs_sub_comm] at hv'
  exact (abs_sub_le _ _ _).trans ((add_le_add (to_center hB h x hu)
    ((abs_sub_le _ _ _).trans (add_le_add he hv'))).trans_eq (by ring))

/-! 余体积至少为 `1/2`，故某个块上存在四次幂不超过 `2Q+1` 的点。
额外的 `1` 使反证中的不等式严格，涵盖 `Q=0` 和恰好半体积。 -/

lemma quartic_nn (S : Set E3) (φ : Field σ hσ X) : 0 ≤ quarticOn S φ :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

lemma volume_lower {S : Set E3} (hS : S ⊆ blockRegion X)
    (hv : (1/2 : ℝ≥0∞) ≤ volume S) :
    (1/2 : ℝ) ≤ ∑ x : X, volume.real (S ∩ cb x.val) := by
  have hs : S ⊆ ⋃ x : X, S ∩ cb x.val := by
    intro y hy
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hS hy)
    obtain ⟨hx',hy'⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx'⟩,hy,hy'⟩
  have he := hv.trans ((measure_mono hs).trans
    (measure_iUnion_fintype_le volume (fun x : X => S ∩ cb x.val)))
  have hfin (x : X) (_ : x ∈ univ) : volume (S ∩ cb x.val) ≠ ∞ :=
    measure_ne_top_of_subset (s := cb x.val) Set.inter_subset_right (by rw [cb_vol]; simp)
  have ht := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) he
  rw [ENNReal.toReal_sum hfin] at ht
  simpa [Measure.real,ENNReal.toReal_div] using ht

lemma anchor (φ : Field σ hσ X) {S : Set E3} (hm : MeasurableSet S) (hS : S ⊆ blockRegion X)
    (hv : (1/2 : ℝ≥0∞) ≤ volume S) :
    ∃ (x : X) (y : E3), y ∈ S ∩ cb x.val ∧
      fieldTrace φ x (zeroIndex 2) y ^ 4 ≤ 2 * quarticOn S φ + 1 := by
  by_contra! hn
  let A := 2 * quarticOn S φ + 1
  have hA : 0 ≤ A := by unfold A; have := quartic_nn S φ; positivity
  have hb (x : X) : volume.real (S ∩ cb x.val) * A ≤
      ∫ y in S ∩ cb x.val, fieldTrace φ x (zeroIndex 2) y ^ 4 := by
    have hs : S ∩ cb x.val ⊆ cube x.val.pos := fun _ hy => cb_sub_cube hy.2
    have hi : IntegrableOn (fun y => fieldTrace φ x (zeroIndex 2) y ^ 4) (S ∩ cb x.val) :=
      ((((fieldHasTraces φ).1 x _).1.pow 4).integrableOn_compact (cube_compact _)).mono_set hs
    have hc : IntegrableOn (fun _ => A) (S ∩ cb x.val) :=
      integrableOn_const (measure_ne_top_of_subset hs (cube_compact _).measure_lt_top.ne)
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on hc hi (hm.inter (cb_meas _)) fun y hy => (hn x y hy).le
  have ht : (1 / 2 : ℝ) * A ≤ quarticOn S φ := by
    refine (mul_le_mul_of_nonneg_right (volume_lower hS hv) hA).trans ?_
    rw [Finset.sum_mul]
    exact sum_le_sum fun x _ => hb x
  unfold A at ht
  linarith

lemma anchor_scaled {d Q u : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hQ : 0 ≤ Q)
    (hu : u ^ 4 ≤ 2 * Q + 1) :
    d ^ (1 / 4 : ℝ) * |u| ≤ 2 + 2 * d * Q := by
  have h₄ : (d ^ (1 / 4 : ℝ) * |u|) ^ 4 ≤ d * (2 * Q + 1) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hd.le,
      show (1/4:ℝ) * (↑(4:ℕ)) = 1 by norm_num,Real.rpow_one,
      show |u| ^ 4 = u ^ 4 by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]]
    exact mul_le_mul_of_nonneg_left hu hd.le
  rcases le_total (d ^ (1 / 4 : ℝ) * |u|) 1 with h | h
  · linarith [mul_nonneg hd.le hQ]
  · have h' := pow_le_pow_right₀ h (by decide : 1 ≤ 4)
    rw [pow_one] at h'
    linarith

lemma scaled_field (hL : 0 < L) (hp : IsPoly L i X) (h8 : X.card ≤ 8)
    {S : Set E3} (hm : MeasurableSet S) (hS : S ⊆ blockRegion X)
    (hv : (1/2 : ℝ≥0∞) ≤ volume S) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hB : 0 ≤ B) (h : PositiveBound φ B) :
    d ^ (1/4 : ℝ) * directionNorm σ hσ X φ ≤ 2 + 2 * d * quarticOn S φ + 96 * B := by
  have hQ := quartic_nn S φ
  have hr : d ^ (1/4 : ℝ) ≤ 1 := Real.rpow_le_one hd.le hd' (by norm_num)
  obtain ⟨z,v,hv',hz⟩ := anchor φ hm hS hv
  have hz' := anchor_scaled hd hd' hQ hz
  refine scaled_norm_le φ (by positivity) (by positivity) ?_
  intro x a u hu
  by_cases ha : a.val = 0
  · rw [show a = zeroIndex 2 from Subtype.ext ha]
    have h₁ := polymer_change hL hp h8 hB h x z hu (cb_sub_cube hv'.2)
    have h₂ := (abs_sub_abs_le_abs_sub _ _).trans h₁
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ d ^ (1/4 : ℝ))
    linarith [mul_le_of_le_one_left hB hr]
  · refine (mul_le_of_le_one_left (abs_nonneg _) hr).trans ((h x a ha u hu).trans ?_)
    linarith [mul_nonneg hd.le hQ]

def coefficient (C κ γ : ℝ) := 98 + 2 / γ + 96 * C / κ

lemma field_linear {C κ γ d G Q : ℝ} (hC : 0 < C) (hk : 0 < κ) (hg : 0 < γ)
    (hd : 0 < d) (hG : 0 ≤ G) (hQ : 0 ≤ Q) :
    2 + 2 * d * Q + 96 * (1 + C * G) ≤
      coefficient C κ γ * (1 + (γ * d * Q + κ * G)) := by
  let E := γ * d * Q + κ * G
  have he : 0 ≤ E := by unfold E; positivity
  have h₁ : 2 * d * Q ≤ (2 / γ) * E := by
    calc
      _ = (2 / γ) * (γ * d * Q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have h₂ : 96 * (C * G) ≤ (96 * C / κ) * E := by
    calc
      _ = (96 * C / κ) * (κ * G) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  change _ ≤ coefficient C κ γ * (1 + E)
  unfold coefficient
  linarith [show 0 ≤ 2 / γ by positivity,show 0 ≤ 96 * C / κ by positivity]

end
end PointwiseEstimates

open PointwiseEstimates CubeSobolev in
/-- 附录 A，B2(ii)。常数与层数、伸缩因子、所选余集及 `d` 无关。 -/
theorem pointwise_field_bound (n σ : ℕ) (hs : 4 ≤ σ) (κ γ : ℝ) (hk : 0 < κ) (hg : 0 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {L i : ℕ}, 0 < L → ∀ {Z : Finset Blk}, IsPoly L i Z → Z.card ≤ 8 →
    ∀ (Y : Set E3), MeasurableSet Y → Y ⊆ blockRegion Z →
      (1/2 : ℝ≥0∞) ≤ volume (blockRegion Z \ Y) →
    ∀ (d : ℝ), 0 < d → d ≤ 1 →
    ∀ (φ : Field σ ((by decide : 2 ≤ 4).trans hs) Z) (j : ℕ), j ≤ n →
      directionNorm σ _ Z φ ^ j ≤ K * d ^ (-(j : ℝ)/4) *
        Real.exp (γ * d * quarticOn (blockRegion Z \ Y) φ) * largeReg κ φ := by
  obtain ⟨C,hC,h⟩ := cube_sobolev σ hs
  have hA : 1 ≤ coefficient C κ γ := by
    unfold coefficient
    linarith [show 0 ≤ 2 / γ by positivity,show 0 ≤ 96 * C / κ by positivity]
  refine ⟨cost n (coefficient C κ γ),cost_pos n hA,?_⟩
  intro L i hL Z hp h8 Y hY _ hv d hd hd' φ j hj
  have hm : MeasurableSet (blockRegion Z) := Z.measurableSet_biUnion fun x _ => cb_meas x
  have hG := gradient_nn φ
  have hQ := quartic_nn (blockRegion Z \ Y) φ
  have hb : PositiveBound φ (1 + C * gradientEnergy φ) := by
    intro x a ha y hy
    have h₁ := h φ x a y hy
    rw [if_neg ha,zero_add] at h₁
    exact (linearize _).trans (add_le_add_right h₁ _)
  rw [largeReg,mul_assoc,← Real.exp_add]
  refine absorb hA (by positivity) hd (apply_nonneg _ _) hj ?_
  exact (scaled_field hL hp h8 (hm.diff hY) Set.sdiff_subset hv hd hd' (by positivity) hb).trans
    (field_linear hC hk hg hd hG hQ)

end ConformalPhi4.BMS
