import ConformalPhi4.Limit.PeriodFactor

/-! 沿末端周期方向的有限和可逐项取两阶导数，并留出 2^|X| 尾权。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Jet Classical

lemma component_add {f h : ℝ → ℂ} (hf : D2at f 0) (hh : D2at h 0) (j : Fin 3) :
    component j (fun t => f t + h t) = component j f + component j h := by
  fin_cases j
  · rfl
  · exact (deriv_add_ev hf hh).eq_of_nhds
  exact (deriv_add_ev hf hh).deriv_eq.trans (deriv_fun_add hf.2 hh.2)

lemma component_zero (j : Fin 3) : component j (fun _ => 0) = 0 := by
  fin_cases j <;> simp [component]

lemma component_sum {ι : Type*} {F : ι → ℝ → ℂ} (s : Finset ι)
    (h : ∀ x ∈ s, D2at (F x) 0) (j : Fin 3) :
    component j (fun t => ∑ x ∈ s, F x t) = ∑ x ∈ s, component j (F x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,component_zero]
  | @insert a s ha ih =>
    have hh (x) (hx : x ∈ s) := h x (mem_insert_of_mem hx)
    simp only [sum_insert ha]
    rw [component_add (h _ (mem_insert_self ..)) (D2at.sum s hh),ih hh]

lemma component_le (j : Fin 3) (f : ℝ → ℂ) :
    ‖component j f‖ ≤ 2 * Jet.J f 0 := by
  have h := le_mul_of_one_le_left (J_nonneg f 0) (one_le_two (α := ℝ))
  fin_cases j
  · exact (norm_le_J f 0).trans h
  · exact (norm_deriv_le_J f 0).trans h
  exact norm_deriv2_le_J f 0

local instance (priority := high) periodSiteEq (a : ℕ) : DecidableEq (Site a) := Classical.typeDecidableEq _
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ κ b : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {B : Finset Blk}
  {u : Sm} {q n a : ℕ} [NeZero a] {w : Activities a}

def pathTerm (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (u : Sm) (w : Activities a)
    (Y : Finset (Site a)) (t : ℝ) :=
  w Y (t • u) * terminalPath a A g μ n u Y t

lemma pathTerm_zero (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (u : Sm) {Y : Finset (Site a)}
    (hw : w Y = 0) (j : Fin 3) : component j (pathTerm A g μ n u w Y) = 0 := by
  have he : pathTerm A g μ n u w Y = fun _ => 0 := by funext t; simp [pathTerm,hw]
  rw [he,component_zero]

omit [NeZero P.L] in
lemma mark_jet (room : JetRoom A) (hw : NormBound A κ w b)
    (hu : Volume.Direction A.S.rg.t (univ : Finset (Site a)) u) (Y : Finset (Site a)) :
    D2at (fun t : ℝ => w Y (t • u)) 0 := by
  obtain ⟨_,_,_,_,_,h⟩ := hw
  have ht : Volume.Direction A.S.rg.h Y u :=
    ⟨hu.1,fun _ _ => (hu.2 _ (mem_univ _)).trans room.radii⟩
  simpa only [show along (w Y) 0 u = fun t : ℝ => w Y (t • u) by funext t; rw [along,zero_add]] using smooth_two ((h Y 0 (periodic_zero _) u ht).1)

theorem pathTerm_bound (room : JetRoom A) (hc : A.Critical g μ) (n : ℕ) (ha : 29 ≤ a)
    (hu : Volume.Direction A.S.rg.t (univ : Finset (Site a)) u) (hw : NormBound A κ w b)
    {y : Site a} (hy : At y w) (j : Fin 3) :
    (∀ Y, D2at (pathTerm A g μ n u w Y) 0) ∧
    (∑ Y, 2^Y.card * ‖component j (pathTerm A g μ n u w Y)‖) ≤ 2*b := by
  have hv (Y) := mark_jet room hw hu Y
  have hr (Y) := terminal_jet room hc n ha hu Y
  refine ⟨fun Y => (hv Y).mul (hr Y).1,?_⟩
  obtain ⟨_,_,k,_,hk,hj⟩ := hw
  have h₁ (Y) : Jet.J (fun t : ℝ => w Y (t • u)) 0 ≤ k Y := by
    have ht : Volume.Direction A.S.rg.h Y u :=
      ⟨hu.1,fun _ _ => (hu.2 _ (mem_univ _)).trans room.radii⟩
    have hh := (hj Y 0 (periodic_zero _) u ht).2
    rw [reg_zero,mul_one] at hh
    simpa only [show along (w Y) 0 u = fun t : ℝ => w Y (t • u) by funext t; rw [along,zero_add]] using (J_two_le _ _).trans hh
  rw [← sum_filter_of_ne (p := fun Y => y ∈ Y) (fun Y _ h =>
    by_contra fun hn => h (by rw [pathTerm_zero A _ _ _ _ (hy Y hn),norm_zero,mul_zero]))]
  have hb := hk.bound y
  rw [rootSum,powerset_univ] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb zero_le_two)
  rw [mul_sum]
  refine sum_le_sum fun Y _ => ?_
  refine (mul_le_mul_of_nonneg_left (component_le ..) (by positivity)).trans ?_
  have h₂ : Jet.J (pathTerm A g μ n u w Y) 0 ≤ k Y * 2^Y.card :=
    (J_mul_le (hv Y) (hr Y).1).trans
      (mul_le_mul (h₁ _) (hr Y).2.1 (J_nonneg ..) (hk.nonneg _))
  have hl : (4:ℝ) ≤ (P.L:ℝ)^5 := (by norm_num : (4:ℝ) ≤ 65536^5).trans
    (pow_le_pow_left₀ (by norm_num) P.large _)
  calc
    _ ≤ 2^Y.card * (2 * (k Y * 2^Y.card)) := by gcongr
    _ = 2 * ((4:ℝ)^Y.card * k Y) := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow]; ring
    _ ≤ _ := by have := hk.nonneg Y; gcongr

end
end ConformalPhi4.Limit
