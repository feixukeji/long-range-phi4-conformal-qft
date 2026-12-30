import ConformalPhi4.UV.Coupling.Joint
import ConformalPhi4.UV.Coupling.TenRegular

/-! 先改变涨落，再改变 Wick 数据。每个因子统一在同一个
细场空间上估计，误差可以用总位移替代。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical
noncomputable section
set_option maxHeartbeats 650000
set_option Elab.async false
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    {D : DCutoff} {O : Orbit P ε} {J : O.S.rg.Shell} {X : Finset Blk} {k n : ℕ}

local notation "V" => BMS.Field 6 (show 2 ≤ 6 by decide) X
local notation "q" => directionNorm 6 (show 2 ≤ 6 by decide) X
variable {h κ b d r : ℝ}

def shiftCost (h b : ℝ) :=
  ∑ j ∈ range 10, h^j / (j.factorial:ℝ) * mixedPrice h b j

lemma shiftCost_nn (hh : 0 ≤ h) (hb : 0 ≤ b) : 0 ≤ shiftCost h b := by
  unfold shiftCost mixedPrice endPrice jetPrice
  exact sum_nonneg fun _ _ => by positivity

lemma shift_jet (K : Order.Activity 10 6 (show 2 ≤ 6 by decide) X)
    (hh : 1 ≤ h) (hk : 0 ≤ κ) (hb : 0 ≤ b)
    (hK : Order.fieldNorm 10 h κ K ≤ ENNReal.ofReal b) (z w x : V) :
    fieldJet h ((fun y => K (z+y)) - (fun y => K (w+y))) x ≤
      ENNReal.ofReal (shiftCost h b * min 1 (q (z-w)) *
        (largeReg κ (w+x) + largeReg κ (z+x))) := by
  have hp := zero_lt_one.trans_le hh
  have ht : ContDiff ℝ 9 K := K.smooth.of_le (by norm_num)
  have hs (t : V) : ContDiff ℝ 9 (fun y => K (t+y)) := ht.comp (contDiff_const.add contDiff_id)
  have hq := le_min zero_le_one (apply_nonneg q (z-w))
  have he (y : V) : 0 < largeReg κ y := Real.exp_pos _
  rw [shiftCost,sum_mul,sum_mul,ENNReal.ofReal_sum_of_nonneg (by
    intro i _; unfold mixedPrice endPrice jetPrice largeReg; positivity)]
  unfold fieldJet activityJet
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_assoc,mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ h^j / (j.factorial:ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [iteratedFDeriv_sub_apply ((hs z).of_le (by exact_mod_cast hj')).contDiffAt
    ((hs w).of_le (by exact_mod_cast hj')).contDiffAt,
    iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left]
  refine iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
  have H := full_diff K hp hk hb hK hj' (w+x) (z+x) _ (fun i => (v i).property.trans hh)
  rw [add_sub_add_right_eq_sub,mul_comm (min _ _),mul_assoc] at H
  exact H

lemma reg_prod (hk : 0 ≤ κ) (u v : V) :
    largeReg κ u ≤ largeReg κ u * largeReg κ v ∧
    largeReg κ v ≤ largeReg κ u * largeReg κ v :=
  ⟨le_mul_of_one_le_right (Real.exp_pos _).le (reg_one hk _),
    le_mul_of_one_le_left (Real.exp_pos _).le (reg_one hk _)⟩

def movingCost (h b : ℝ) := b + 2 * shiftCost h b

lemma lower_norm (h κ : ℝ) (f : V → ℂ) :
    fieldNorm h κ f ≤ Order.fieldNorm 10 h κ f := by
  unfold fieldNorm Order.fieldNorm
  refine iSup_mono fun y => ?_
  rw [div_eq_mul_inv,div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  unfold fieldJet activityJet Order.fieldJet
  exact sum_le_sum_of_subset (range_mono (by decide : 10 ≤ 10+1))

lemma shift_norm {f : Space X → ℂ} {A a : ℝ} (ha : 0 ≤ a) (hf : fieldNorm h κ f ≤ ENNReal.ofReal a)
    (hr : Regular f) (t x : V) (he : largeReg κ (t+x) ≤ A) :
    fieldJet h (fun y : Space X => f (t+y)) x ≤ ENNReal.ofReal (a*A) := by
  have heq : fieldJet h (fun y : Space X => f (t+y)) x = fieldJet h f (t+x) := by
    obtain ⟨K,eK⟩ := hr
    rw [← eK]
    exact fieldJet_shift h K t x
  exact heq.trans_le ((fieldJet_le_fieldNorm_mul h κ f (t+x)).trans
    ((mul_le_mul hf (ENNReal.ofReal_le_ofReal he) zero_le zero_le).trans_eq
      (ENNReal.ofReal_mul ha).symm))

lemma tri {u v a : V → ℂ} (hu : Regular u) (hv : Regular v) (ha : Regular a) (h : ℝ) (x : V) :
    fieldJet h (u-a) x ≤ fieldJet h (u-v) x + fieldJet h (v-a) x := by
  have he : u-a = fun y => (u-v) y + (v-a) y :=
    funext fun y => (sub_add_sub_cancel (u y) (v y) (a y)).symm
  rw [he]
  exact jet_add (hu.sub hv) (hv.sub ha) h x

lemma shift_gap_cost {a c u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    ENNReal.ofReal (c*a*(v+u)) + ENNReal.ofReal (b*d*(u*v)) ≤
      ENNReal.ofReal ((b + 2*c) * (u*v) * (d+a)) := by
  have hu' := zero_le_one.trans hu
  have hv' := zero_le_one.trans hv
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he := add_le_add (le_mul_of_one_le_left hv' hu) (le_mul_of_one_le_right hu' hv)
  refine (add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hc ha)) le_rfl).trans ?_
  linarith only [show 0 ≤ b*(u*v)*a by positivity,show 0 ≤ 2*c*(u*v)*d by positivity]

lemma shifted_pair {f g : Space X → ℂ} (hh : 1 ≤ h) (hk : 0 ≤ κ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hf : Regular f) (hg : Regular g)
    (ht : ∃ K : Order.Activity 10 6 (show 2 ≤ 6 by decide) X, K.toFun = f)
    (hF : Order.fieldNorm 10 h κ f ≤ ENNReal.ofReal b)
    (hG : fieldNorm h κ g ≤ ENNReal.ofReal b)
    (hD : fieldNorm h κ (f-g) ≤ ENNReal.ofReal (b*d))
    (z w x : V) (hr : d + min 1 (q (z-w)) ≤ r) :
    JetPair h r (movingCost h b * (largeReg κ (z+x) * largeReg κ (w+x))) x
      (fun y : Space X => f (z+y)) (fun y : Space X => g (w+y)) := by
  have hc := shiftCost_nn (zero_le_one.trans hh) hb
  have ha := reg_prod hk (z+x) (w+x)
  have hu : 0 < largeReg κ (z+x) := Real.exp_pos _
  have hv : 0 < largeReg κ (w+x) := Real.exp_pos _
  let A := largeReg κ (z+x) * largeReg κ (w+x)
  have hA : 0 ≤ A := mul_nonneg hu.le hv.le
  have h₉ := (lower_norm h κ f).trans hF
  have hle : b*A ≤ movingCost h b*A :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg zero_le_two hc)) hA
  refine JetPair.relax (r := d + min 1 (q (z-w))) ?_ hr
  refine ⟨mul_nonneg (add_nonneg hb (mul_nonneg zero_le_two hc)) hA,hf.shift z,hg.shift w,
    (shift_norm hb h₉ hf z x ha.1).trans (ENNReal.ofReal_le_ofReal hle),
    (shift_norm hb hG hg w x ha.2).trans (ENNReal.ofReal_le_ofReal hle),?_⟩
  have hs : fieldJet h ((fun y : Space X => f (z+y)) - (fun y : Space X => f (w+y))) x ≤
      ENNReal.ofReal (shiftCost h b * min 1 (q (z-w)) *
        (largeReg κ (w+x) + largeReg κ (z+x))) := by
    obtain ⟨K,rfl⟩ := ht
    exact shift_jet K hh hk hb hF z w x
  have he := shift_norm (mul_nonneg hb hd) hD (hf.sub hg) w x ha.2
  refine (tri (hf.shift z) (hf.shift w) (hg.shift w) h x).trans ?_
  exact (add_le_add hs he).trans (shift_gap_cost (le_min zero_le_one (apply_nonneg q _))
    hb hc hd (reg_one hk _) (reg_one hk _))

def rate (O : Orbit P ε) (X : Finset Blk) (k : ℕ) (d : ℝ) (ζ : Sm) :=
  d + ∑ x ∈ X, charge O k x ζ

lemma rate_nn (O : Orbit P ε) (X : Finset Blk) (k : ℕ) (hd : 0 ≤ d) (ζ) :
    0 ≤ rate O X k d ζ := add_nonneg hd (sum_nonneg fun _ _ => charge_pos ..)

lemma rate_le (O : Orbit P ε) (k : ℕ) (d : ℝ) (ζ : Sm) {Y : Finset Blk} (hy : X ⊆ Y) :
    d + min 1 (q (cut X (linked O k ζ) - cut X ζ)) ≤ rate O Y k d ζ := by
  rw [← map_sub]
  exact add_le_add le_rfl ((charge_sum O X k ζ).trans
    (sum_le_sum_of_subset_of_nonneg hy (fun _ _ _ => charge_pos ..)))

lemma same_bound (f : Space X → ℂ) (h κ b : ℝ) :
    fieldNorm h κ (f-f) ≤ ENNReal.ofReal b := by
  rw [sub_self]
  change fieldNorm h κ (fun _ : Space X => 0) ≤ _
  simp [fieldNorm]

lemma R_pair (ht : O.Ten) (hx : IsPoly P.L 0 X) (k : ℕ) (hd : 0 ≤ d) (ζ : Sm)
    {Y : Finset Blk} (hy : X ⊆ Y) (φ : V) :
    JetPair O.S.rg.h (rate O Y k d ζ)
      (movingCost O.S.rg.h (remCost O) *
        (largeReg P.κ (cut X (linked O k ζ) + φ) * largeReg P.κ (cut X ζ + φ))) φ
      (translated O k X (linked O k ζ)) (translated O k X ζ) := by
  have hu := ht.adm k
  have hr : Regular ((O.x k).R X) := (O.adm k).regular X hx
  exact shifted_pair (f := (O.x k).R X) (g := (O.x k).R X) ((by norm_num : (1:ℝ) ≤ 30).trans O.S.width) P.κp.le (remCost_nn O) hd
    hr hr (hu.regular X hx) ((le_polymerNorm P.odd.pos le_rfl hx
      (fun Y => Order.fieldNorm 10 O.S.rg.h P.κ ((O.x k).R Y))).trans hu.activity)
    (rem_bound O k hx) (same_bound ..)
    (cut X (linked O k ζ)) (cut X ζ) φ (rate_le O k d ζ hy)

end
end ConformalPhi4.Flow.FC.UV.Coupling
