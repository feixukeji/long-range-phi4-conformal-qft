import ConformalPhi4.BMS.ContoursJet

/-! 势差的共同端点估计。取两个四次积分中较小的一个，故两端的指数
具有同一衰减。零场时该积分为零。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling QEstimate Extract CubeSobolev Classical
open private PotentialEstimate.coeff PotentialEstimate.stable_radius PotentialEstimate.scale
  PotentialEstimate.minus_potential PotentialEstimate.piece_formula
  from ConformalPhi4.BMS.Potential
open private PEstimate.action PEstimate.action_formula PEstimate.gap_bound PEstimate.poly
  PEstimate.fourth PEstimate.jet_exp_diff PEstimate.price PEstimate.price_two
  from ConformalPhi4.BMS.PBound
open private potential_add from ConformalPhi4.BMSPotentialUpdate
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} {l : Blk}
  {g m z : ℂ} {K₁ A B d b b' s h t Z r κ α : ℝ}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

def pot (g m : ℂ) (b : ℝ) (φ : V) := -potential Set.univ g m b φ
def quart (φ : V) := quarticOn Set.univ φ
lemma quart_nn (φ : V) : 0 ≤ quart φ := PointwiseEstimates.quartic_nn _ _
lemma quart_zero : quart (0 : V) = 0 := by
  unfold quart quarticOn
  refine sum_eq_zero fun x _ => ?_
  rw [Set.univ_inter]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (cb_meas x.val)] with y hy
  have h0 := trace_le_direction (0 : V) x (zeroIndex 2) (cb_sub_cube hy)
  rw [map_zero,abs_nonpos_iff] at h0
  simp [h0]

lemma quart_full (φ : V) : quarticOn (blockRegion X) φ = quart φ := by
  refine sum_congr rfl fun x _ => ?_
  rw [Set.inter_eq_self_of_subset_right (show cb x.val ⊆ blockRegion X from
    fun _ hy => Set.mem_biUnion x.property hy), Set.univ_inter]

lemma pot_smooth (hs : 4 ≤ σ) (g m : ℂ) (b : ℝ) :
    ContDiff ℝ n (pot (hσ := hσ) (X := X) g m b) := by
  unfold pot
  rw [PotentialEstimate.minus_potential]
  exact ContDiff.sum fun x _ => (PotentialEstimate.piece_formula (trace_bound_uniform hs)
    MeasurableSet.univ g m b x n).1

def res (i : X) : V →L[ℝ] Field σ hσ {i.val} :=
  ⟨restrictField (singleton_subset_iff.mpr i.property),continuous_restrictField _⟩

lemma res_eval (i : X) (φ : V) {y : E3} (hy : y ∈ cb i.val) :
    blockValue (res i φ) y = fieldTrace φ i (zeroIndex 2) y :=
  trace_restrictField (singleton_subset_iff.mpr i.property) φ
    ⟨i.val, mem_singleton_self _⟩ (zeroIndex 2) (cb_sub_cube hy)

lemma pot_sum (g m : ℂ) (b : ℝ) (φ : V) :
    pot g m b φ = ∑ i : X, PEstimate.action g m b (res i φ) := by
  unfold pot PEstimate.action potential
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => congrArg Neg.neg ?_
  rw [sum_eq_single_of_mem ⟨i.val,mem_singleton_self _⟩ (mem_univ _),Set.univ_inter]
  · refine setIntegral_congr_fun (cb_meas _) fun y hy => ?_
    simp only [← res_eval i φ hy,blockValue]
  · exact fun j _ hj => False.elim (hj (Subtype.ext (mem_singleton.mp j.property)))

lemma quart_res (i : X) (φ : V) : PEstimate.fourth (res i φ) ≤ quart φ := by
  unfold PEstimate.fourth quart quarticOn
  rw [sum_eq_single_of_mem ⟨i.val,mem_singleton_self _⟩ (mem_univ _)]
  · refine le_trans ?_ (single_le_sum (f := fun j : X => ∫ y in Set.univ ∩ cb j.val,
      fieldTrace φ j (zeroIndex 2) y ^ 4) (fun _ _ => integral_nonneg fun _ => by positivity)
      (mem_univ i))
    rw [Set.univ_inter]
    exact le_of_eq (setIntegral_congr_fun (cb_meas _) fun y hy => congrArg (·^4) (res_eval i φ hy))
  · exact fun j _ hj => False.elim (hj (Subtype.ext (mem_singleton.mp j.property)))

lemma pull_jets {Y : Finset Blk} {u : Field σ hσ Y → ℂ} {φ : V}
    (T : V →L[ℝ] Field σ hσ Y) (ht : ∀ ψ, directionNorm σ hσ Y (T ψ) ≤ q ψ)
    (hu : Jets (directionNorm σ hσ Y) (T φ) h n A u) :
    Jets q φ h n A (u ∘ T) := by
  refine ⟨hu.nn,hu.smooth.comp T.contDiff,fun j hj v hv => ?_⟩
  rw [T.iteratedFDeriv_comp_right hu.smooth φ (by exact_mod_cast hj),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact hu.bound j hj _ (fun i => (ht _).trans (hv i))

def gapFee (B : ℝ) := 2 * PEstimate.poly B
lemma gapFee_one (hB : 1 ≤ B) : 1 ≤ gapFee B := by
  unfold gapFee PEstimate.poly
  linarith [one_le_pow₀ (n := 2) hB]

lemma gap_jets (hs : 4 ≤ σ) (hx : X.card ≤ 2) (hB : 1 ≤ B) (hd : 0 ≤ d)
    (hg : ‖g‖ ≤ 3*d) (hm : ‖m‖ ≤ d) (hb : |b| ≤ B) (hb' : |b'| ≤ B)
    (hh : 0 < h) (hZ : 1 ≤ Z) (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hsh : s*h ≤ Z)
    (ζ φ ξ : V) (hz : q ζ ≤ Z) (he : ξ = ζ+φ ∨ ξ = φ) :
    Jets q φ h n (gapFee B * (d/s^3) * Z^5 * (1 + s^4 * quart ξ))
      (fun ψ => pot g m b (ζ+ψ) - pot g m b' ψ) := by
  let a := PEstimate.poly B * (d/s^3) * Z^5
  have hzp := zero_lt_one.trans_le hZ
  have ha : 0 ≤ a := by unfold a PEstimate.poly; positivity
  let F := fun i : X => fun ψ => PEstimate.action g m b (res i (ζ+ψ)) -
    PEstimate.action g m b' (res i ψ)
  have hf (i : X) : Jets q φ h n (a * (1 + s^4 * quart ξ)) (F i) := by
    let T := res (hσ := hσ) i
    have ht (ψ : V) : directionNorm σ hσ {i.val} (T ψ) ≤ q ψ :=
      direction_restrictField (singleton_subset_iff.mpr i.property) ψ
    have htr : TraceBound σ hσ {i.val} := trace_bound_uniform hs
    have hu : 0 ≤ PEstimate.fourth (T ξ) := quart_nn _
    have hx' : T ξ = T ζ + T φ ∨ T ξ = T φ := by
      rcases he with rfl|rfl
      · exact Or.inl (map_add T _ _)
      · exact Or.inr rfl
    have hj := from_coeff (n := n) (φ := T φ) hh
      (by positivity : 0 ≤ a * (1+s^4*PEstimate.fourth (T ξ)))
      ((((PEstimate.action_formula htr g m b n).1.comp
        (contDiff_const (c := T ζ) |>.add contDiff_id))).sub
        (PEstimate.action_formula htr g m b' n).1)
      (fun j _ => PEstimate.gap_bound htr hB hd hg hm hb hb' hh.le hZ hs₀ hs₁ hsh
        (T ζ) (T φ) (T ξ) ((ht _).trans hz) hx' j)
    have eq : F i = (fun ψ => PEstimate.action g m b (T ζ+ψ) - PEstimate.action g m b' ψ) ∘ T := by
      funext ψ; simp only [F,T,Function.comp_apply,map_add]
    rw [eq]
    exact (pull_jets T ht hj).mono (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (quart_res i ξ) (by positivity))) ha)
  simp_rw [pot_sum,← sum_sub_distrib]
  refine (Stability.sum_jets univ (F := F) (fun i _ => hf i)).mono ?_
  rw [card_univ,Fintype.card_coe]
  have := quart_nn ξ
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hx : (X.card:ℝ) ≤ 2)
    (by positivity : 0 ≤ a * (1+s^4*quart ξ))).trans_eq ?_
  unfold a gapFee; ring

def damp (g m : ℂ) (b : ℝ) (ψ : V) := Complex.exp (pot g m b ψ)

structure Width (n : ℕ) (B d s h t : ℝ) : Prop where
  big : 1 ≤ B
  dp : 0 < d
  small : d ≤ (PotentialEstimate.scale n B)⁻¹ ^ 4
  hp : 0 < h
  hs : d*h^4 ≤ (PotentialEstimate.scale n B)⁻¹ ^ 4
  sp : 0 < s
  one : s ≤ 1
  tp : 0 < t
  rel : d/s^3 ≤ t
  rel' : d^(2-1/6:ℝ)/s^3 ≤ t^2

structure Couplings (B A d b b' : ℝ) (g m : ℂ) : Prop where
  re : d/2 ≤ g.re
  gnorm : ‖g‖ ≤ 3*d
  mnorm : ‖m‖ ≤ d
  mass : ‖m‖ ≤ A*d^(2-1/6:ℝ)
  cov : |b| ≤ B
  scaled : |b'| ≤ B

section Endpoints
variable (hs : 4 ≤ σ) (W : Width n B d s h t) (G : Couplings B A d b b' g m)
  {ζ φ ξ : Field σ hσ X}

include hs W G in
lemma endpoint (hx : X.card ≤ 2) {u : ℝ} (ζ φ : V)
    (ha : u ≤ d*quart (ζ+φ)) (hb : u ≤ d*quart φ) :
    Bound n h φ (fun ψ => damp g m b (ζ+ψ)) (4 * Real.exp (-(u/4))) ∧
    Bound n h φ (damp g m b') (4 * Real.exp (-(u/4))) := by
  have e (c : ℝ) (hc : |c| ≤ B) (y : V) (hy : u ≤ d*quart y) :
      Bound n h y (damp g m c) (4 * Real.exp (-(u/4))) := by
    refine ⟨by positivity,(pot_smooth hs g m c).cexp,?_⟩
    have hcard : positiveBlocks X Set.univ ≤ 2 := (card_filter_le ..).trans hx
    refine (PotentialEstimate.stable_radius n W.big (trace_bound_uniform hs)
      MeasurableSet.univ W.dp W.small G.re G.gnorm G.mnorm hc W.hp W.hs y).trans
        (ENNReal.ofReal_le_ofReal ?_)
    unfold quart at hy
    exact mul_le_mul ((pow_le_pow_right₀ one_le_two hcard).trans_eq (by norm_num))
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by norm_num)
  have h₁ := e b G.cov _ ha
  refine ⟨⟨h₁.nn,h₁.smooth.comp (contDiff_const.add contDiff_id),?_⟩,e b' G.scaled _ hb⟩
  simpa only [fieldJet,iteratedFDeriv_comp_add_left] using h₁.jet

end Endpoints

def allowance (B A : ℝ) := gapFee B * (1 + A)

lemma allowance_one (hB : 1 ≤ B) (ha : 0 < A) : 1 ≤ allowance B A :=
  one_le_mul_of_one_le_of_one_le (gapFee_one hB) (le_add_of_nonneg_right ha.le)

lemma choose_end (ζ φ : V) (hd : 0 < d) (he : s^4 = d ∨ φ = 0) :
    ∃ ξ, (ξ = ζ + φ ∨ ξ = φ) ∧ s^4 * quart ξ ≤ d * quart (ζ+φ) ∧
      s^4 * quart ξ ≤ d * quart φ ∧ (s^4 = d ∨ ξ = 0) := by
  rcases he with he|rfl
  · rw [he]
    rcases le_total (d*quart (ζ+φ)) (d*quart φ) with h|h
    · exact ⟨_,Or.inl rfl,le_rfl,h,Or.inl rfl⟩
    · exact ⟨_,Or.inr rfl,h,le_rfl,Or.inl rfl⟩
  · exact ⟨0,Or.inr rfl,by rw [quart_zero,mul_zero]; exact mul_nonneg hd.le (quart_nn _),
      by rw [quart_zero,mul_zero,mul_zero],Or.inr rfl⟩

lemma decay3 {u : ℝ} (hu : 0 ≤ u) : Real.exp (-(u/4)) * (1+u)^3 ≤ 12^3 := by
  have h : 1+u ≤ 12 * Real.exp (u/12) := by linarith [Real.add_one_le_exp (u/12)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_left_comm,← Real.exp_add,
    show -(u/4) + (↑(3:ℕ):ℝ)*(u/12) = 0 by push_cast; ring,Real.exp_zero,mul_one]

def pFee (n : ℕ) (B A : ℝ) := 4 * singleFee n * allowance B A ^ 3 * 12^3

lemma pFee_pos (n : ℕ) (hB : 1 ≤ B) (ha : 0 < A) : 0 < pFee n B A := by
  have := zero_lt_one.trans_le (allowance_one hB ha)
  have := singleFee_pos n
  unfold pFee; positivity

lemma neg_diff (g m : ℂ) (b b' : ℝ) (ζ ψ : Field σ hσ {l}) :
    pot g m b (ζ+ψ) - pot g m b' ψ = -diffV g m b b' ζ ψ := by unfold pot diffV; ring

theorem single_point (hn : 1 ≤ n) (hs : 4 ≤ σ) (W : Width n B d s h t)
    (ha : 0 < A) (G : Couplings B A d b b' g m)
    (ζ φ : Field σ hσ {l}) (hZ : 1 ≤ Z) (hz : directionNorm σ hσ {l} ζ ≤ Z)
    (hsh : s*h ≤ Z) (he : s^4 = d ∨ φ = 0) (hr : 0 < r) (hzt : ‖z‖*t ≤ r) :
    Bound n h φ (single g m b b' z ζ) (pFee n B A * powers r * Z^15) := by
  obtain ⟨ξ,hx,h₁,h₂,_⟩ := choose_end ζ φ W.dp he
  let u := s^4 * quart ξ
  let w := allowance B A * Z^5 * (1+u)
  have hu : 0 ≤ u := mul_nonneg (by positivity) (quart_nn _)
  have hD := allowance_one W.big ha
  have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hZ)) (le_add_of_nonneg_right hu)
  have hcard : ({l} : Finset Blk).card ≤ 2 := by simp
  have hd := W.dp
  have ht := W.tp
  have hs' := W.sp
  have hZ' := zero_lt_one.trans_le hZ
  have hfee := zero_lt_one.trans_le (gapFee_one W.big)
  have hg : gapFee B ≤ allowance B A :=
    le_mul_of_one_le_right hfee.le (le_add_of_nonneg_right ha.le)
  let p := fun ψ => pot g 0 b (ζ+ψ) - pot g 0 b' ψ
  let v := fun ψ => pot 0 m b (ζ+ψ) - pot 0 m b' ψ
  have hp : Jets (directionNorm σ hσ {l}) φ h n (t*w) p := by
    refine (gap_jets hs hcard W.big hd.le G.gnorm (by simpa using hd.le : ‖(0:ℂ)‖ ≤ d)
      G.cov G.scaled W.hp hZ W.sp W.one hsh ζ φ ξ hz hx).mono ?_
    calc
      _ ≤ allowance B A * t * Z^5 * (1+u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hg W.rel (by positivity) (zero_le_one.trans hD)) (by positivity)) (by positivity)
      _ = _ := by unfold w; ring
  have hv : Jets (directionNorm σ hσ {l}) φ h n ((t*w)^2) v := by
    refine (gap_jets hs hcard W.big (by positivity : 0 ≤ A*d^(2-1/6:ℝ))
      (by rw [norm_zero]; positivity : ‖(0:ℂ)‖ ≤ _) G.mass G.cov G.scaled W.hp
        hZ W.sp W.one hsh ζ φ ξ hz hx).mono ?_
    calc
      _ = gapFee B * A * (d^(2-1/6:ℝ)/s^3) * Z^5 * (1+u) := by unfold u; ring
      _ ≤ allowance B A * t^2 * Z^5 * (1+u) := by
        have hg' : gapFee B*A ≤ allowance B A :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hfee.le
        gcongr
        exact W.rel'
      _ = t^2*w := by unfold w; ring
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ hw (by decide : 2 ≠ 0)) (sq_nonneg _)
  obtain ⟨hf,hf'⟩ := endpoint hs W G hcard ζ φ h₁ h₂
  have ea (x : Field σ hσ {l}) (b : ℝ) : pot g 0 b x + pot 0 m b x = pot g m b x := by
    unfold pot
    rw [← neg_add, potential_add,add_zero,zero_add]
  have eq (ψ) : damp g m b (ζ+ψ) = damp g m b' ψ * Complex.exp (p ψ + v ψ) := by
    unfold damp p v
    rw [← Complex.exp_add]
    congr 1
    linear_combination (ea ψ b') - (ea (ζ+ψ) b)
  have hh := single_estimate hn W.hp hp hv hf' hf eq hr hw (z := z)
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hzt (zero_le_one.trans hw)))
  dsimp only at hh
  simp only [p,v,neg_diff,neg_sq,← sub_eq_add_neg] at hh
  refine hh.mono ?_
  have hwp := zero_lt_one.trans_le hD
  have := singleFee_pos n
  have := powers_pos hr
  calc
    _ = 4 * singleFee n * allowance B A ^ 3 * powers r * Z^15 *
        (Real.exp (-(u/4)) * (1+u)^3) := by unfold w u; ring
    _ ≤ 4 * singleFee n * allowance B A ^ 3 * powers r * Z^15 * 12^3 :=
      mul_le_mul_of_nonneg_left (decay3 hu) (by positivity)
    _ = _ := by unfold pFee; ring

end
end ConformalPhi4.BMS.Order.Interpolation
