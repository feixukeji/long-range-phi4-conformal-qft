import ConformalPhi4.Volume.WickJet

/-! Passing from the unnormalized activity jet to the weighted gas
hypothesis at the terminal scale. -/
open Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling GasLog Jet Cluster Classical

variable {ι : Type} {T : ι → ι → Prop} {Λ : Finset ι}
  {v : ι → ℝ → ℝ} {k : Finset ι → ℝ → ℝ} {θ δ : ℝ}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε : ℝ} {A : D.Dynamics P ε}

structure JetRoom (A : D.Dynamics P ε) : Prop extends TerminalRoom A where
  jet : vConstant P * ε + 6*endCost P ε ≤ Real.log 2/10

theorem jet_eventually (h : Boosted P 27) (D : DCutoff) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P e, JetRoom A := by
  have ht : Continuous fun e => vConstant P*e + 6*endCost P e := by unfold endCost; fun_prop
  have he : vConstant P*0 + 6*endCost P 0 < Real.log 2/10 := by
    simp only [endCost,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
    exact div_pos (Real.log_pos one_lt_two) (by norm_num)
  filter_upwards [terminal_eventually h D,mem_nhdsWithin_of_mem_nhds
    (ht.continuousAt.preimage_mem_nhds (ge_mem_nhds he))] with e h₀ h₁ A
  exact ⟨h₀ A,h₁⟩

lemma J_two_le (g : ℝ → ℂ) (s : ℝ) : Jet.J g s ≤ JetN.Jn 9 g s :=
  (JetK.J_two g s).trans (sum_le_sum_of_subset_of_nonneg (f := fun m => ‖iteratedDeriv m g s‖ / m.factorial)
    (range_subset_range.mpr (by decide : JetK.nj+1 ≤ 9+1)) (fun _ _ _ => by positivity))

lemma smooth_two {g : ℝ → ℂ} (h : ContDiff ℝ 9 g) : Jet.D2at g 0 :=
  JetK.D2at.two ((h.of_le (by exact_mod_cast (show JetK.nj ≤ 9 by decide))).contDiffAt)

theorem gas_jet_of_sum (room : JetRoom A)
    (hr : ∀ x, T x x) (hs : ∀ x y, T x y → T y x)
    (hd : ∀ x ∈ Λ, (Λ.filter (T x)).card ≤ 27)
    (hv : ∀ x, D2at (fun s => (v x s:ℂ)) 0 ∧ Jet.J (fun s => (v x s:ℂ)) 0 ≤ vConstant P * ε)
    (hk : ∀ Y, ¬ Conn T Y → ∀ s, k Y s = 0)
    (hu : ∀ Y, D2at (fun s => (k Y s:ℂ)) 0)
    (hb : ∀ x ∈ Λ, ∑ Y ∈ Λ.powerset.filter (fun Y => x ∈ Y),
      ((P.L:ℝ)^5)^Y.card * Jet.J (fun s => (k Y s:ℂ)) 0 ≤ endCost P ε) :
    JetGas T Λ v k (vConstant P*ε) (endCost P ε) := by
  let F := fun i s => Complex.exp (v i s:ℂ)
  have hf (i) : D2at (F i) 0 := (hv i).1.cexp
  have hj (i) : Jet.J (F i) 0 ≤ 2 := by
    refine (J_exp (hv i).1).trans ?_
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    linarith [(hv i).2,room.jet,endCost_nonneg P ε,Real.log_pos one_lt_two]
  have he (Y) : (fun s => (lineGas v k Y s:ℂ)) =
      (fun s => (k Y s:ℂ) * ∏ i ∈ Y, F i s) := by
    funext s; simp only [lineGas,activity,F,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_exp]
  refine ⟨⟨fun Y => Jet.J (fun s => (k Y s:ℂ)) 0 * 2^Y.card,hr,hs,hd,?_,?_,?_,
    room.quarter,by norm_num⟩,fun i _ => hv i,hk,endCost_nonneg _ _,
    mul_nonneg (vConstant_pos _).le A.S.small.range.1.le,room.jet⟩
  · intro Y; rw [he]; exact (hu Y).mul (D2at.prod _ (fun i _ => hf i))
  · intro Y _
    rw [he]
    refine (J_mul_le (hu Y) (D2at.prod _ (fun i _ => hf i))).trans
      (mul_le_mul_of_nonneg_left ((J_prod_le _ (fun i _ => hf i)).trans ?_) (J_nonneg ..))
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => J_nonneg ..) (fun _ _ => hj _)
  intro x hx
  refine le_trans (sum_le_sum fun Y _ => ?_) (hb x hx)
  rw [mul_comm _ ((2:ℝ)^Y.card),← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((show (4096:ℝ)*2^27*2 ≤ 65536^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) P.large _)) _) (J_nonneg ..)

end
end ConformalPhi4.Volume
