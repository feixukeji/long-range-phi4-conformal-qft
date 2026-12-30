import ConformalPhi4.Point.BandUnit
import ConformalPhi4.Point.AdvanceGap

/-! 两个固定源的红外尾界及括号小量。所有常数都在 ε 之前选择。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp Limit
open Dynamics.Frame Initial EndPoint
set_option maxHeartbeats 2900000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B t J : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C B} {ν : Law}

theorem band_mixed (D : DCutoff) (U : PairPlan P) :
    ∃ H ≥ (0:ℝ), ∀ {ε g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
      {ν : Law} (d : WardCase F U ν), ∀ n t, |t| ≤ 1 →
      ∃ v : A.RealV, A.combined v.val ≤ H*ε ∧ ∀ l : ℕ,
        bracket D P ε d.data.vol n (l+1) t =
          F.centeredValue (n+1) (coarseSource D P ε t) v l := by
  obtain ⟨M,hM,h⟩ := fixed_ball D
  let X := EndPoint.blocks 3
  let a := shiftGap D P M 3 X
  let b := startPrice D P M 3 + fillPrice P X
  let T := sourceMass D
  have ha : 0 ≤ a := shiftGap_nn D P hM 3 X
  have hp := (start_pos D P M 3).le
  have hq := (fill_pos P X).le
  have hb : 0 ≤ b := add_nonneg hp hq
  have hn := (sourceBound_pos U.src T).le
  refine ⟨gapPrice U T a b + sourceBound U.src T * T,
    add_nonneg (gapPrice_nn _ _ _ hb) (mul_nonneg hn (sourceMass_nn _)),?_⟩
  intro ε g μ C B A F ν d n t ht
  have he := A.S.small.range.1
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ he.le hε)
  have hr : (1:ℝ)+2 ≤ (3:ℕ) := by norm_num
  have hX := Initial.blocks_poly P.odd.pos 3
  have hj := (Initial.encloses_blocks hr (fixed_support D t)).located (fixed_cs D t)
  have hx : Δ₀ ∈ Initial.nextRegion P.L X := by
    rw [← parent_origin P]
    exact next_mem P.L (X := EndPoint.blocks 3) (Initial.mem_blocks.mpr (by simp))
  obtain ⟨h₁,h₂,_,p,ep,ip⟩ := shifted_unit F.critical F.small.1.1 F.units h₀ (h t ht) hr n
  obtain ⟨hm,h₃,h₄,_⟩ := unit_bound F.critical F.small.1.1 F.units n hX
  have h₅ := (large_double (.inl rfl)).trans h₄
  obtain ⟨q,eq,iq⟩ := realize h₀ hX hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₅)
  rw [← ep] at h₁ h₂
  rw [← eq] at h₃ h₅
  obtain ⟨v,hv,_,sv⟩ := F.advance_bound d.ctx.ready (fixed_mass D ht) ip h₁ hp h₂ hj n hx
  obtain ⟨w,hw,_,sw⟩ := F.advance_bound d.ctx.ready (fixed_mass D ht) iq h₃ hq h₅ hj n hx
  have hs : Volume.star A 0 0 (values p-values q) ≤ ENNReal.ofReal (a*ε) := by
    rw [ep,eq]
    exact unit_change F hX (h t ht) hr n
  have hl : Volume.large A 0 0 (2*P.κ) (values p-values q) ≤ ENNReal.ofReal b := by
    rw [show b = startPrice D P M 3 + fillPrice P X from rfl,
      ENNReal.ofReal_add hp hq]
    exact (large_difference ip.2.1 iq.2.1 _).trans (add_le_add h₂ h₅)
  have hh : Anchored.size (v-w).val ≤ stepPrice U T * b := by
    rw [Submodule.coe_sub,show b = startPrice D P M 3 + fillPrice P X from rfl,mul_add]
    exact (map_sub_le_add _ _ _).trans (add_le_add sv.size_le sw.size_le)
  have hg := advance_gap d.ctx ip iq hj (fixed_mass D ht) ha hb hs hl hv hw hh
  have ht' := fixed_mass D ht
  obtain ⟨Q⟩ := F.change d.ctx.ready.source d.ctx.small hj.1 ht' n
  rw [ep] at hv
  rw [eq] at hw
  refine ⟨v-w + Q.map (F.unitR n),?_,fun l => split_band d n l ht v w hv hw Q⟩
  rw [Submodule.coe_add,add_mul,mul_right_comm (sourceBound U.src T)]
  exact (combined_add ..).trans (add_le_add hg (Q.centered.trans
    (mul_le_mul_of_nonneg_left ht' (mul_nonneg hn he.le))))

private lemma tail_price {r x e : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (he : 0 ≤ e) (m : ℕ) :
    e * (2*x) * r^m ≤ (2*x/r) * (1 + ((m+1:ℕ):ℝ)) * r^(m+1) * e := by
  rw [pow_succ]
  field_simp
  push_cast
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

private lemma scale_le (ht : t ∈ ({1,1/2} : Set ℝ)) : |t| ≤ 1 := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl|rfl <;> norm_num

theorem bracket_bounds (D : DCutoff) (U : PairPlan P) :
    ∃ T K : ℝ, ∀ {ε g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
      {ν : Law} (d : WardCase F U ν),
      BracketTail D P ε d.data.vol T (decayRate P) ∧ BracketSmall D P ε d.data.vol K := by
  obtain ⟨H,hH,h⟩ := band_mixed D U
  let W := 2 * endPrice U (sourceMass D) H
  refine ⟨W / decayRate P,W+H,?_⟩
  intro ε g μ C B A F ν d
  constructor
  · intro n m k hm hk t ht
    have ht' := scale_le ht
    obtain ⟨v,hcost,hv⟩ := h d n t ht'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hv l,hv i]
    have hr := rate_budget U (sourceMass D)
    exact (centered_tail d.ctx (sourceMass_nn D) (coarse_located D P ε t)
      (coarse_mass A ht') hH hcost (n+1) i l (by omega)).trans
      (tail_price hr.rp (endPrice_nn _ _ hH) A.S.small.range.1.le _)
  intro n m hm t ht
  have ht' := scale_le ht
  obtain ⟨v,hcost,hv⟩ := h d n t ht'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hs := centered_tail d.ctx (sourceMass_nn D) (coarse_located D P ε t)
    (coarse_mass A ht') hH hcost (n+1) 0 i (Nat.zero_le _)
  rw [pow_zero,mul_one,mul_comm ε] at hs
  rw [hv i,add_mul]
  refine (abs_sub_le _ (F.centeredValue _ _ v 0) _).trans (add_le_add hs ?_)
  rw [centeredValue,F.end_unit d.ctx.links.input d.ctx.cuts,add_sub_cancel_left]
  exact (terminal_star (d.ctx.links.input.bound (n+1)) v).trans ((le_max_left ..).trans hcost)

end
end ConformalPhi4.Point
