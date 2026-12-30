import ConformalPhi4.TheoremDPointStatement
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! 最近邻奇性的降维。删去第一个点 z，把 z 及其最近点 j 的代价
一起付为一条边的平方。其余指向 z 的边改指向 j，长度至多翻倍。 -/
open MeasureTheory Finset
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC
set_option maxHeartbeats 900000

variable {n : ℕ} {Δ : ℝ}

/-- 构型空间的补集是有限多个真线性子空间之并。 -/
theorem ae_conf (n : ℕ) : ∀ᵐ x : Fin n → R3, x ∈ Conf (Fin n) R3 := by
  suffices h : ∀ᵐ x : Fin n → R3, ∀ i j, i ≠ j → x i ≠ x j from
    h.mono fun _ hx i j he => by_contra fun hn => hx i j hn he
  simp only [ae_all_iff]
  intro i j h
  let f : (Fin n → R3) →ₗ[ℝ] R3 := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => R3) i -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => R3) j
  have hz : volume (LinearMap.ker f : Set (Fin n → R3)) = 0 := by
    refine Measure.addHaar_submodule _ _ fun ht => ?_
    obtain ⟨z,hz⟩ := exists_ne (0:R3)
    have hh : Pi.single i z ∈ LinearMap.ker f := by rw [ht]; exact Submodule.mem_top
    simp [LinearMap.mem_ker,f,h.symm,hz] at hh
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hz
  change x i - x j = 0
  exact sub_eq_zero.mpr (by_contra fun hn => hx hn)

def edge (Δ : ℝ) (z : R3) : ℝ := max 1 (‖z‖ ^ (-Δ))

def peak (Δ : ℝ) (x : Fin n → R3) (i : Fin n) : ℝ :=
  univ.sup' ⟨i,mem_univ _⟩ fun j => edge Δ (x i - x j)

def envelope (Δ : ℝ) (x : Fin n → R3) := ∏ i, peak Δ x i

lemma edge_one (Δ : ℝ) (z : R3) : 1 ≤ edge Δ z := le_max_left _ _

lemma edge_zero (hΔ : 0 < Δ) : edge Δ 0 = 1 := by
  simp [edge,Real.zero_rpow (neg_ne_zero.mpr hΔ.ne')]

lemma edge_le_peak (Δ : ℝ) (x : Fin n → R3) (i j : Fin n) :
    edge Δ (x i - x j) ≤ peak Δ x i :=
  le_sup' (fun k => edge Δ (x i - x k)) (mem_univ j)

lemma peak_one (Δ : ℝ) (x : Fin n → R3) (i : Fin n) : 1 ≤ peak Δ x i :=
  (edge_one ..).trans (edge_le_peak Δ x i i)

lemma envelope_one (Δ : ℝ) (x : Fin n → R3) : 1 ≤ envelope Δ x :=
  one_le_prod fun i _ => peak_one _ _ i

lemma peak_meas (Δ : ℝ) (i : Fin n) : Measurable (fun x : Fin n → R3 => peak Δ x i) := by
  let g := fun j (x : Fin n → R3) => edge Δ (x i - x j)
  have h : Measurable (univ.sup' ⟨i,mem_univ _⟩ g) :=
    Finset.measurable_sup' _ fun j _ => by unfold g edge; fun_prop
  convert! h using 1
  funext x
  exact (Finset.sup'_apply ⟨i,mem_univ _⟩ g x).symm

lemma envelope_meas (Δ : ℝ) (n : ℕ) : Measurable (envelope (n := n) Δ) :=
  Finset.measurable_prod _ fun i _ => peak_meas Δ i

lemma nearest_le_envelope (hn : 2 ≤ n) (x : Fin n → R3) (Δ : ℝ) :
    (∏ i, neighborDistance hn x i ^ (-Δ)) ≤ envelope Δ x := by
  refine prod_le_prod (fun i _ => ?_) (fun i _ => ?_) <;>
    unfold neighborDistance <;>
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf'
      (show (univ.erase i).Nonempty by
        rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]; omega)
        (fun j => ‖x i - x j‖) <;> rw [hj]
  · positivity
  exact (le_max_right _ _).trans (edge_le_peak Δ x i j)

private lemma double_edge {u v : R3} (hΔ : 0 < Δ) (hv : v ≠ 0)
    (h : ‖v‖ ≤ 2 * ‖u‖) : edge Δ u ≤ (2:ℝ)^Δ * edge Δ v := by
  refine max_le (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hΔ.le)
    (edge_one ..)) ?_
  have he := Real.rpow_le_rpow_of_nonpos (div_pos (norm_pos_iff.mpr hv) (by norm_num : (0:ℝ) < 2)) (show ‖v‖ / 2 ≤ ‖u‖ by
    linarith) (neg_nonpos.mpr hΔ.le)
  rw [Real.div_rpow (norm_nonneg _) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul,mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

lemma envelope_step [NeZero n] (hΔ : 0 < Δ) (x : Fin (n+1) → R3)
    (hx : Function.Injective x) :
    ∃ j : Fin n, envelope Δ x ≤
      ((2:ℝ)^Δ)^n * (edge Δ (x 0 - x j.succ))^2 * envelope Δ (fun i => x i.succ) := by
  let y := fun i : Fin n => x i.succ
  obtain ⟨j,_,hj⟩ := univ.exists_min_image (fun i => ‖x 0 - y i‖) univ_nonempty
  let e := edge Δ (x 0 - y j)
  let c := (2:ℝ)^Δ
  have hc : 1 ≤ c := Real.one_le_rpow (by norm_num) hΔ.le
  have he : 1 ≤ e := edge_one ..
  have h0 : peak Δ x 0 ≤ e := by
    apply Finset.sup'_le
    intro k _
    cases k using Fin.cases with
    | zero => rw [sub_self,edge_zero hΔ]; exact he
    | succ i =>
      have hn : x 0 - y j ≠ 0 := sub_ne_zero.mpr (hx.ne (Fin.succ_ne_zero j).symm)
      exact max_le_max le_rfl (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hn)
        (hj i (mem_univ _)) (by linarith))
  let w : Fin n → ℝ := fun i => if i = j then e else 1
  have hw (i) : 1 ≤ w i := by unfold w; split <;> first | exact he | exact le_rfl
  have hb (i : Fin n) : peak Δ x i.succ ≤ c * w i * peak Δ y i := by
    apply Finset.sup'_le
    intro k _
    cases k using Fin.cases with
    | succ r =>
      exact (edge_le_peak Δ y i r).trans (le_mul_of_one_le_left
        (zero_le_one.trans (peak_one ..)) (one_le_mul_of_one_le_of_one_le hc (hw i)))
    | zero =>
      by_cases hi : i = j
      · subst i
        have hu : edge Δ (x j.succ - x 0) = e := by unfold e y edge; rw [norm_sub_rev]
        rw [hu,show w j = e by simp [w]]
        exact (le_mul_of_one_le_left (zero_le_one.trans he) hc).trans
          (le_mul_of_one_le_right (by unfold c; positivity) (peak_one ..))
      have hv : y i - y j ≠ 0 := sub_ne_zero.mpr (hx.ne (Fin.succ_injective n |>.ne hi))
      have hd : ‖y i - y j‖ ≤ 2 * ‖x i.succ - x 0‖ := by
        refine (norm_sub_le_norm_sub_add_norm_sub (y i) (x 0) (y j)).trans ?_
        rw [show x i.succ = y i from rfl, norm_sub_rev (y i)]
        linarith [hj i (mem_univ _)]
      rw [show w i = 1 by simp [w,hi],mul_one]
      exact (double_edge hΔ hv hd).trans (mul_le_mul_of_nonneg_left
        (edge_le_peak _ _ _ _) (zero_le_one.trans hc))
  refine ⟨j,?_⟩
  unfold envelope
  rw [Fin.prod_univ_succ]
  refine (mul_le_mul h0 (prod_le_prod (fun i _ => zero_le_one.trans (peak_one ..))
    (fun i _ => hb i)) (prod_nonneg (fun _ _ => zero_le_one.trans (peak_one ..)))
    (zero_le_one.trans he)).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    show ∏ i, w i = e by simp [w]]
  change e * (c ^ n * e * _) = c ^ n * e ^ 2 * ∏ i, peak Δ y i
  ring

end
end ConformalPhi4.Point
