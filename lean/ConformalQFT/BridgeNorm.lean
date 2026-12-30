import ConformalQFT.BridgeSource

/-! The weighted total of the periodic jets is subadditive, and it
controls the contribution of a mark to the terminal gas ratio. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local Supported JetBd RootBound reg Controlled along ratio)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local instance high] siteEq

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε κ b c : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a] {W U : Activities a}

namespace Mass

lemma increase (h : Mass A κ W b) (he : b ≤ c) : Mass A κ W c := by
  obtain ⟨w,hn,hs,hj⟩ := h
  exact ⟨w,hn,hs.trans he,hj⟩

lemma add (h : Mass A κ W b) (h' : Mass A κ U c) : Mass A κ (W+U) (b+c) := by
  obtain ⟨w,hn,hs,hj⟩ := h
  obtain ⟨v,hv,ht,hk⟩ := h'
  refine ⟨w+v,fun X => add_nonneg (hn X) (hv X),?_,fun X => (hj X).add (hk X)⟩
  simp only [Pi.add_apply,mul_add,sum_add_distrib]
  exact add_le_add hs ht

lemma sub (h : Mass A κ W b) (h' : Mass A κ U c) : Mass A κ (W-U) (b+c) := by
  obtain ⟨w,hn,hs,hj⟩ := h
  obtain ⟨v,hv,ht,hk⟩ := h'
  refine ⟨w+v,fun X => add_nonneg (hn X) (hv X),?_,fun X => (hj X).sub (hk X)⟩
  simp only [Pi.add_apply,mul_add,sum_add_distrib]
  exact add_le_add hs ht

lemma smul (h : Mass A κ W b) (z : ℂ) : Mass A κ (z • W) (‖z‖*b) := by
  obtain ⟨w,hn,hs,hj⟩ := h
  refine ⟨fun X => ‖z‖*w X,fun X => mul_nonneg (norm_nonneg _) (hn X),?_,
    fun X => (hj X).smul z⟩
  simpa only [mul_sum,mul_left_comm ‖z‖] using mul_le_mul_of_nonneg_left hs (norm_nonneg z)

lemma double (h : Mass A P.κ W b) : Mass A (2*P.κ) W b := by
  obtain ⟨w,hn,hs,hj⟩ := h
  exact ⟨w,hn,hs,fun X => (hj X).enlarge (hn X) (by linarith [P.κp])⟩

lemma control (h : Mass A κ W b) (hl : Local W) : Controlled κ W := by
  obtain ⟨w,hn,_,hj⟩ := h
  exact ⟨hl,fun X => (hj X).growth (Volume.h_pos A).le (hn X)⟩

lemma shift (h : Mass A P.κ W b) {H : Sm} (hp : H ∈ DCutoff.periodicSet a)
    (hh : ∀ X : Finset (Volume.Site a), reg (2*P.κ) X H ≤ c) :
    Mass A (2*P.κ) (fun X φ => W X (φ+H)) (c*b) := by
  obtain ⟨k,hn,hs,hk⟩ := h
  have hc : 0 ≤ c := (Volume.reg_pos _ ∅ _).le.trans (hh ∅)
  refine ⟨fun X => c*k X,fun X => mul_nonneg hc (hn X),?_,?_⟩
  · simpa only [mul_sum,mul_left_comm c] using mul_le_mul_of_nonneg_left hs hc
  intro X φ hφ f hf
  have hφ' : φ+H ∈ DCutoff.periodicSet a := fun x z => congrArg₂ (· + ·) (hφ x z) (hp x z)
  have he : along (fun ψ => W X (ψ+H)) φ f = along (W X) (φ+H) f :=
    funext fun t => congrArg _ (add_right_comm _ _ _)
  rw [he]
  obtain ⟨hd,hj⟩ := hk X _ hφ' f hf
  refine ⟨hd,hj.trans ((mul_le_mul_of_nonneg_left ((Volume.reg_add P.κp.le _ _ _).trans
    (mul_le_mul_of_nonneg_left (hh _) (Volume.reg_pos ..).le)) (hn X)).trans_eq ?_)⟩
  ring

lemma terminal_mark (h : Mass A κ W b) (y : A.S.rg.Point)
    (hr : ∀ X, ‖ratio (onSite A y c 0) (fun Y => U Y 0) X‖ ≤ 2^X.card) :
    ‖marked A y c U W 0 / gas A y c U 0‖ ≤ b := by
  obtain ⟨w,hn,hs,hj⟩ := h
  have hL : (2:ℝ) ≤ (P.L:ℝ)^5 :=
    (show (2:ℝ) ≤ P.L by linarith [P.large]).trans (le_self_pow₀ P.L1.le (by decide))
  rw [marked,Volume.Marked,Ins.insertOne,sum_div]
  refine (norm_sum_le ..).trans ((sum_le_sum fun X _ => ?_).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun X _ _ =>
      mul_nonneg (by positivity) (hn X))).trans hs))
  rw [mul_div_assoc,norm_mul,mul_comm _ (w X)]
  have he := (hj X 0 (Volume.periodic_zero a) 0 (Volume.Direction.zero (Volume.h_pos A).le X)).2
  rw [Volume.reg_zero,mul_one] at he
  have h₀ : ‖W X 0‖ ≤ w X := by
    simpa only [along,zero_smul,add_zero] using (JetN.norm_le_Jn 9 (along (W X) 0 0) 0).trans he
  exact mul_le_mul h₀ ((hr X).trans (pow_le_pow_left₀ zero_le_two hL _)) (norm_nonneg _) (hn X)

end Mass
end
end ConformalQFT.Lattice.Bridge
