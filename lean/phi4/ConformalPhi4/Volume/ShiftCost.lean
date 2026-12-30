import ConformalPhi4.Volume.ShiftRegion

/-! Translation uses the spare factor two in the initial regulator. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a] {X B : Finset Blk} {H : Sm} {κ b : ℝ}
    {s : Finset (Site a)} {K : Activities a} {k : Data A} {w : Sequence}

omit [NeZero a] in
lemma reg_add (hκ : 0 ≤ κ) (s : Finset (Site a)) (φ ψ : Sm) :
    reg κ s (φ+ψ) ≤ reg (2*κ) s φ * reg (2*κ) s ψ := by
  rw [reg,reg,reg,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
  let R := restrictSmooth 6 (by decide) {block 0 (rep i)}
  have hh := largeReg_add_le hκ (R φ) (R ψ)
  rw [← map_add] at hh
  simp only [R,largeReg_restrictSmooth,prod_singleton] at hh
  exact hh

omit [NeZero a] in
theorem wrap_cost (hκ : 0 ≤ κ) (h : Confined B H) (hb : Level B) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ X : Finset (Site a),
      reg κ X (wrap a h.compact) ≤ largeReg κ (restrictSmooth 6 (by decide) B H) := by
  obtain ⟨r,hr⟩ := (window_eventually hb).exists
  filter_upwards [wrap_blocks h.compact B,eventually_ge_atTop (2*r+2)] with a hh ha _ X
  have hm : ∀ i ∉ project a B, siteG κ (wrap a h.compact) i = 1 := by
    intro i hi
    have hz : ∀ y ∈ cb (block 0 (rep i)), (wrap a h.compact:E3 → ℝ) y = ((0:Sm):E3 → ℝ) y :=
      fun y hy => wrap_zero h (by change reduce a (rep i) ∉ _; rwa [reduce_rep]) (cb_sub_cube hy)
    unfold siteG
    rw [G_congr _ _ hz]
    simpa only [reg,prod_singleton,siteG] using reg_zero {i} κ
  have he : reg κ (univ : Finset (Site a)) (wrap a h.compact) =
      reg κ (project a B) (wrap a h.compact) :=
    (prod_subset (subset_univ _) fun i _ hi => hm i hi).symm
  refine (reg_mono hκ (subset_univ _) _).trans_eq (he.trans ?_)
  rw [reg_lift (wrap_periodic _) ((chart_lift ha).mono (chart_contains a hr)),chart_section ha hr,
    largeReg_restrictSmooth,largeReg_restrictSmooth]
  exact prod_congr rfl fun x hx => G_congr x κ (hh x hx)

def shifted (hH : CompactPath H) (w : Sequence) : Sequence :=
  fun a _ X φ => w a X (φ + wrap a hH)

lemma NormBound.shift {c : ℝ} (hw : NormBound A P.κ K b)
    (hp : H ∈ periodicSet a) (hh : ∀ s : Finset (Site a), reg (2*P.κ) s H ≤ c) :
    NormBound A (2*P.κ) (fun X φ => K X (φ+H)) (c*b) := by
  obtain ⟨hl,hs,k,ht,hb,hk⟩ := hw
  have hc : 0 ≤ c := (reg_pos _ ∅ _).le.trans (hh ∅)
  refine ⟨?_,?_,fun X => c*k X,?_,⟨fun X => mul_nonneg hc (hb.nonneg X),?_⟩,?_⟩
  · apply local_of_parametric
    intro β _ u X hu
    exact hl.eval (u := fun t => u t+H) (fun x hx => (hu x hx).add measurable_const)
  · intro X hx; funext φ; simp only [hs _ hx,Pi.zero_apply]
  · intro X hx; simp only [ht _ hx,mul_zero]
  · intro i
    simpa only [rootSum,mul_sum,mul_left_comm c] using mul_le_mul_of_nonneg_left (hb.bound i) hc
  intro X φ hφ f hf
  have hφ' : φ+H ∈ periodicSet a := fun x z => congrArg₂ (· + ·) (hφ x z) (hp x z)
  have he : along (fun ψ => K X (ψ+H)) φ f = along (K X) (φ+H) f :=
    funext fun t => congrArg _ (add_right_comm _ _ _)
  rw [he]
  obtain ⟨hd,hj⟩ := hk X _ hφ' f hf
  refine ⟨hd,hj.trans ((mul_le_mul_of_nonneg_left ((reg_add P.κp.le _ _ _).trans
    (mul_le_mul_of_nonneg_left (hh _) (reg_pos ..).le)) (hb.nonneg X)).trans_eq ?_)⟩
  ring

omit [NeZero a] in
theorem Agrees.shift (hw : Agrees A w k) (hr : Readable A k) (hH : CompactPath H) :
    Agrees A (shifted hH w) (Limit.move A H k) := by
  intro X hx
  filter_upwards [hw X hx,wrap_blocks hH X] with a hh ht _ φ hp
  have hp' : φ+wrap a hH ∈ periodicSet a :=
    fun x z => congrArg₂ (· + ·) (hp x z) (wrap_periodic hH x z)
  rw [shifted,hh _ hp']
  have he : evalData A k X (φ+wrap a hH) = evalData A k X (φ+H) :=
    hr.eq (fun x hx y hy => congrArg ((φ:E3 → ℝ) y + ·) (ht x hx y hy))
  rw [he,evalData,evalData,Limit.move,map_add]

omit [NeZero a] in
theorem fits_shift {C : Finset Blk} (hb : IsPoly P.L 0 B) (hr : Readable A k)
    (hv : ValidOn A k) (hw : Agrees A w k) (h : Confined C H) (hC : Level C)
    (hn : ∃ b, ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], NormBound A P.κ (w a) b ∧ Carries (w a) B) :
    Fits A B (shifted h.compact w) (Limit.move A H k) := by
  refine ⟨hb,hr.translated H,?_,?_,hw.shift hr h.compact⟩
  · intro X hx
    simpa only [Limit.move,zero_add,evalData] using hv X hx H
  obtain ⟨b,hb'⟩ := hn
  refine ⟨largeReg (2*P.κ) (restrictSmooth 6 (by decide) C H)*b,?_⟩
  filter_upwards [hb',wrap_cost (mul_nonneg zero_le_two P.κp.le) h hC] with a hh ht _
  refine ⟨hh.1.shift (wrap_periodic _) ht,fun y hy X hx => ?_⟩
  funext φ
  simp only [shifted,hh.2 y hy X hx,Pi.zero_apply]

end
end ConformalPhi4.Volume
