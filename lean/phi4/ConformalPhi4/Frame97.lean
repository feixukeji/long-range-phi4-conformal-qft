/-
真正的光滑场上，引理 9.7(b) 所需的标架与标度条件：`λ = L^{-Δ}`，`δ = 45/L`。

在第 `i` 层的块 `y`（中心 `c`）处，以 `ψ = L^{iΔ} φ(L^i ·)` 表示场：`e φ = ψ(c)/h`，`d_μ φ = ∂_μψ(c)/h`，
`1` 是 `ψ ≡ h`，`x_μ` 是 `ψ(u) = h (u_μ - c_μ)`。余项由新块内沿直线的二阶 Taylor 展开控制。
-/
import ConformalPhi4.FieldCInst
import ConformalPhi4.RieszU
import ConformalPhi4.Lemma97

open MeasureTheory Filter Topology Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice

/-! ### 导数的初等性质 -/

/-- 凸集上一阶导数有界，则函数 Lipschitz。 -/
lemma grad_lip {D : Set E3} (hD : Convex ℝ D) (φ : Sm) {c : ℝ} (h0 : 0 ≤ c)
    (h : ∀ x ∈ D, ∀ ν, |(pd ν φ : E3 → ℝ) x| ≤ c) {y z : E3} (hy : y ∈ D) (hz : z ∈ D) :
    |(φ : E3 → ℝ) y - (φ : E3 → ℝ) z| ≤ 3 * c * ‖y - z‖ := by
  have h1 : ∀ x ∈ D, ‖fderiv ℝ (φ : E3 → ℝ) x‖ ≤ 3 * c := fun x hx => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h2 : v = ∑ ν, v ν • (Pi.single ν (1 : ℝ) : E3) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h2]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ ν ∈ Finset.univ, ‖fderiv ℝ (φ : E3 → ℝ) x (v ν • (Pi.single ν (1 : ℝ) : E3))‖ ≤ c * ‖v‖ := by
      intro ν _
      rw [map_smul, norm_smul, mul_comm]
      exact mul_le_mul (h x hx ν) (norm_le_pi_norm v ν) (norm_nonneg _) h0
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; ring
  have := hD.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ => sm_diff φ x) h1 hz hy
  rwa [Real.norm_eq_abs] at this

/-- 不超过二阶的导数的分类。 -/
lemma pa_cases {α : Fin 3 → ℕ} (hα : α 0 + α 1 + α 2 ≤ 2) (φ : Sm) :
    pa α φ = φ ∨ (∃ ν, pa α φ = pd ν φ) ∨ ∃ μ ν, pa α φ = pd μ (pd ν φ) := by
  have h : pa α φ = ((pd 0 : Module.End ℝ Sm) ^ α 0) (((pd 1 : Module.End ℝ Sm) ^ α 1)
      (((pd 2 : Module.End ℝ Sm) ^ α 2) φ)) := rfl
  rw [h]
  generalize α 0 = a at *
  generalize α 1 = b at *
  generalize α 2 = c at *
  have h2 : ∀ ν, ((pd ν : Module.End ℝ Sm) ^ 2) = pd ν * pd ν := fun ν => pow_two _
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  have hc : c ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first
    | (exfalso; omega)
    | (left; simp only [pow_zero, Module.End.one_apply]; done)
    | (right; left; simp only [pow_zero, pow_one, Module.End.one_apply]; exact ⟨_, rfl⟩)
    | (right; right; simp only [pow_zero, pow_one, h2, Module.End.mul_apply, Module.End.one_apply]
       exact ⟨_, _, rfl⟩)

lemma le_C2_two {a : Fin 3 → ℤ} (φ : Sm) (μ ν : Fin 3) {y : E3} (hy : y ∈ cube a) :
    |(pd μ (pd ν φ) : E3 → ℝ) y| ≤ C2 a φ := by
  have key : ∀ μ ν : Fin 3, μ ≤ ν → |(pd μ (pd ν φ) : E3 → ℝ) y| ≤ C2 a φ := fun μ ν h => by
    have h1 := le_C2 φ (α := Pi.single μ 1 + Pi.single ν 1) (by
      fin_cases μ <;> fin_cases ν <;> simp) hy
    have h2 : pa (Pi.single μ 1 + Pi.single ν 1) φ = pd μ (pd ν φ) := by
      revert h
      fin_cases μ <;> fin_cases ν <;> intro h <;>
        first | (exact absurd h (by decide)) | simp [pa, pow_two, Module.End.mul_apply]
    rwa [h2] at h1
  rcases le_total μ ν with h | h
  · exact key μ ν h
  · rw [pd_comm]; exact key ν μ h

@[simp] lemma cst_apply (c : ℝ) (y : E3) : (cst c : E3 → ℝ) y = c := rfl

@[simp] lemma crdF_apply (ν : Fin 3) (c : ℝ) (y : E3) : (crdF ν c : E3 → ℝ) y = y ν - c := rfl

/-- 一阶 Taylor 多项式。 -/
noncomputable def aff (G : Sm) (y : E3) : Sm :=
  (G : E3 → ℝ) y • cst 1 + ∑ ν, (pd ν G : E3 → ℝ) y • crdF ν (y ν)

lemma pd_aff (G : Sm) (y : E3) (μ : Fin 3) : pd μ (aff G y) = cst ((pd μ G : E3 → ℝ) y) := by
  ext u
  rw [aff, map_add, map_smul, pd_cst, smul_zero, zero_add, map_sum]
  simp only [map_smul, pd_crd]
  fin_cases μ <;> simp [Fin.sum_univ_three]

/-- 减去一阶 Taylor 多项式后的余项。 -/
lemma tay97 {G : Sm} {D : Set E3} (hD : Convex ℝ D) {y : E3} (hy : y ∈ D) (hr : ∀ u ∈ D, ‖u - y‖ ≤ 15) {m : ℝ}
    (hm : 0 ≤ m) (h : ∀ u ∈ D, ∀ μ ν, |(pd μ (pd ν G) : E3 → ℝ) u| ≤ m) {u : E3} (hu : u ∈ D) :
    |(G - aff G y : Sm).1 u| ≤ 2025 * m ∧ (∀ μ, |(pd μ (G - aff G y) : E3 → ℝ) u| ≤ 45 * m) ∧
      ∀ μ ν, |(pd μ (pd ν (G - aff G y)) : E3 → ℝ) u| ≤ m := by
  have e1 : ∀ μ, pd μ (G - aff G y) = pd μ G - cst ((pd μ G : E3 → ℝ) y) := fun μ => by
    rw [map_sub, pd_aff]
  have h1 : ∀ v ∈ D, ∀ μ, |(pd μ (G - aff G y) : E3 → ℝ) v| ≤ 45 * m := fun v hv μ => by
    have h2 := grad_lip hD (pd μ G) hm (fun x hx ν => h x hx ν μ) hv hy
    rw [e1]
    change |(pd μ G : E3 → ℝ) v - (pd μ G : E3 → ℝ) y| ≤ _
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_left (hr v hv) (by positivity : 0 ≤ 3 * m)
    linarith
  refine ⟨?_, h1 u hu, fun μ ν => ?_⟩
  · have h2 := grad_lip hD (G - aff G y) (by positivity) h1 hu hy
    have h3 : ((G - aff G y : Sm) : E3 → ℝ) y = 0 := by
      change (G : E3 → ℝ) y - (aff G y : E3 → ℝ) y = 0
      have : (aff G y : E3 → ℝ) y = (G : E3 → ℝ) y := by
        simp [aff, Fin.sum_univ_three]
      rw [this, sub_self]
    rw [h3, sub_zero] at h2
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_left (hr u hu) (by positivity : 0 ≤ 3 * (45 * m))
    linarith
  · rw [e1, map_sub, pd_cst, sub_zero]; exact h u hu μ ν

/-! ### 标架 -/

variable (P : CPar) (L : ℕ)

/-- `lv` 的逆。 -/
noncomputable def ulv (j : ℕ) : Sm →ₗ[ℝ] Sm := scl ((L : ℝ) ^ ((j : ℝ) * P.dφ))⁻¹ ((L : ℝ) ^ j)⁻¹

lemma lv_ulv (hL : 0 < L) (j : ℕ) (ψ : Sm) : lv P L j (ulv P L j ψ) = ψ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  ext y
  rw [lv_apply, ulv, scl_apply, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- 块的中心（以块的边长为单位）。 -/
def ctr (y : Blk) : E3 := fun k => (y.pos k : ℝ)

/-- 光滑场上的标架。 -/
noncomputable def frm (hL : Odd L) (y : Blk) : Frame (fld P L hL) y where
  one := ulv P L y.lev (cst P.h)
  ξ ν := ulv P L y.lev (P.h • crdF ν (y.pos ν))
  e := P.h⁻¹ • (evl (ctr y) ∘ₗ lv P L y.lev)
  d ν := P.h⁻¹ • (evl (ctr y) ∘ₗ pd ν ∘ₗ lv P L y.lev)
  e_meas := ((ev_meas_at _).comp (scl_meas _ _)).const_mul P.h⁻¹
  d_meas ν := ((ev_meas_at _).comp ((pd_meas ν).comp (scl_meas _ _))).const_mul P.h⁻¹
  e_le φ := by
    change |P.h⁻¹ * (lv P L y.lev φ : E3 → ℝ) (ctr y)| ≤ pn P L y φ
    rw [pn_apply, abs_mul, abs_of_pos (inv_pos.2 (hpos P))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hpos P).le)
    have h1 := le_C2 (a := y.pos) (lv P L y.lev φ) (α := 0) (by simp) (ctr_mem _)
    rwa [pa_zero] at h1
  d_le ν φ := by
    change |P.h⁻¹ * (pd ν (lv P L y.lev φ) : E3 → ℝ) (ctr y)| ≤ pn P L y φ
    rw [pn_apply, abs_mul, abs_of_pos (inv_pos.2 (hpos P))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hpos P).le)
    have h1 := le_C2 (a := y.pos) (lv P L y.lev φ) (α := Pi.single ν 1) (by fin_cases ν <;> simp) (ctr_mem _)
    rwa [pa_single] at h1
  e_one := by
    change P.h⁻¹ * (lv P L y.lev (ulv P L y.lev (cst P.h)) : E3 → ℝ) (ctr y) = 1
    rw [lv_ulv P L hL.pos, cst_apply, inv_mul_cancel₀ (hpos P).ne']
  e_ξ ν := by
    change P.h⁻¹ * (lv P L y.lev (ulv P L y.lev (P.h • crdF ν (y.pos ν))) : E3 → ℝ) (ctr y) = 0
    rw [lv_ulv P L hL.pos]
    change P.h⁻¹ * (P.h * ((y.pos ν : ℝ) - y.pos ν)) = 0
    rw [sub_self, mul_zero, mul_zero]
  d_one ν := by
    change P.h⁻¹ * (pd ν (lv P L y.lev (ulv P L y.lev (cst P.h))) : E3 → ℝ) (ctr y) = 0
    rw [lv_ulv P L hL.pos, pd_cst]; exact mul_zero _
  d_ξ ν ν' := by
    change P.h⁻¹ * (pd ν (lv P L y.lev (ulv P L y.lev (P.h • crdF ν' (y.pos ν')))) : E3 → ℝ) (ctr y) = _
    rw [lv_ulv P L hL.pos, map_smul, pd_crd]
    change P.h⁻¹ * (P.h * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ (hpos P).ne', one_mul]; rfl

/-- 下一层的场控制这一层的场：`|∂^α ψ_i(u)| ≤ L^{-Δ-|α|} ‖ψ_{i+1}‖_{C²}`。 -/
lemma lv_down (hL : 0 < L) (i : ℕ) (f : Sm) {a : Fin 3 → ℤ} {u : E3} (hu : (L : ℝ)⁻¹ • u ∈ cube a) :
    |(lv P L i f : E3 → ℝ) u| ≤ ((L : ℝ) ^ P.dφ)⁻¹ * C2 a (lv P L (i + 1) f) ∧
      (∀ ν, |(pd ν (lv P L i f) : E3 → ℝ) u| ≤ ((L : ℝ) ^ P.dφ)⁻¹ * (L : ℝ)⁻¹ * C2 a (lv P L (i + 1) f)) ∧
      ∀ μ ν, |(pd μ (pd ν (lv P L i f)) : E3 → ℝ) u| ≤
        ((L : ℝ) ^ P.dφ)⁻¹ * ((L : ℝ)⁻¹) ^ 2 * C2 a (lv P L (i + 1) f) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hc : 0 < (L : ℝ) ^ P.dφ := Real.rpow_pos_of_pos hL' _
  have hs := lv_succ P L hL i f
  refine ⟨?_, fun ν => ?_, fun μ ν => ?_⟩
  · have h1 := le_C2 (lv P L (i + 1) f) (α := 0) (by simp) hu
    rw [pa_zero] at h1
    conv_lhs at h1 => rw [hs, scl_apply, smul_inv_smul₀ hL'.ne', abs_mul, abs_of_pos hc]
    rwa [← le_inv_mul_iff₀ hc] at h1
  · have h1 := le_C2 (lv P L (i + 1) f) (α := Pi.single ν 1) (by fin_cases ν <;> simp) hu
    rw [pa_single] at h1
    have hc2 : 0 < (L : ℝ) ^ P.dφ * L := by positivity
    conv_lhs at h1 => rw [hs, pd_scl, scl_apply, smul_inv_smul₀ hL'.ne', abs_mul, abs_of_pos hc2]
    rw [← le_inv_mul_iff₀ hc2, mul_inv] at h1
    exact h1
  · have h1 := le_C2_two (lv P L (i + 1) f) μ ν hu
    have hc2 : 0 < (L : ℝ) ^ P.dφ * L * L := by positivity
    conv_lhs at h1 => rw [hs, pd_scl, pd_scl, scl_apply, smul_inv_smul₀ hL'.ne', abs_mul, abs_of_pos hc2]
    rw [← le_inv_mul_iff₀ hc2, mul_inv, mul_inv, mul_assoc (((L : ℝ) ^ P.dφ)⁻¹), ← pow_two] at h1
    exact h1

/-- **标度条件成立**，`λ = L^{-Δ}`，`δ = 45/L`。 -/
theorem frm_sc (hL : Odd L) {y x : Blk} (hmid : ∀ k, y.pos k = L * (up (L := L) y).pos k)
    (hx : x ∈ kids L {up (L := L) y}) (hd : ∀ k, |x.pos k - y.pos k| ≤ 14) :
    (frm P L hL y).Sc {x} (up (L := L) y) ((L : ℝ) ^ P.dφ)⁻¹ (45 / L) := by
  classical
  have hL0 : 0 < L := hL.pos
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hc : 0 < (L : ℝ) ^ P.dφ := Real.rpow_pos_of_pos hL' _
  have hh := hpos P
  set l := up (L := L) y with hl
  have hxu : up (L := L) x = l := (Bulk.kids_one hL (i := y.lev) (l := l) (by simp [hl, up])).1 hx
  have hlev : x.lev = y.lev := by
    have := congrArg Blk.lev hxu; simpa [hl, up] using this
  have hpx : par L x.pos = l.pos := congrArg Blk.pos hxu
  -- `D`：新块内、离中心不超过 15 的点
  set D : Set E3 := {u | (L : ℝ)⁻¹ • u ∈ cube l.pos} ∩ Metric.closedBall (ctr y) 15 with hD
  have hDc : Convex ℝ D := by
    refine Convex.inter ?_ (convex_closedBall _ _)
    exact (cube_convex l.pos).is_linear_preimage (IsLinearMap.isLinearMap_smul _)
  have hyD : ctr y ∈ D := by
    refine ⟨?_, Metric.mem_closedBall_self (by norm_num)⟩
    have : (L : ℝ)⁻¹ • ctr y = fun k => (l.pos k : ℝ) := by
      funext k
      change (L : ℝ)⁻¹ * (y.pos k : ℝ) = _
      rw [hmid k]; push_cast; field_simp
    change (L : ℝ)⁻¹ • ctr y ∈ cube l.pos
    rw [this]; exact ctr_mem _
  have hxD : cube x.pos ⊆ D := fun u hu => by
    rw [mem_cube] at hu
    refine ⟨?_, ?_⟩
    · change (L : ℝ)⁻¹ • u ∈ cube l.pos
      rw [mem_cube, ← hpx]
      intro k
      have h1 : (2 * |(x.pos k : ℝ) - L * (par L x.pos k : ℤ)|) ≤ L - 1 := by
        have := par_bound hL (x.pos k); exact_mod_cast this
      have h2 := abs_sub_le (u k) (x.pos k) (L * (par L x.pos k : ℤ))
      have h3 : (L : ℝ)⁻¹ * u k - (par L x.pos k : ℤ) = (L : ℝ)⁻¹ * (u k - L * (par L x.pos k : ℤ)) := by
        field_simp
      change |(L : ℝ)⁻¹ * u k - (par L x.pos k : ℤ)| ≤ 1 / 2
      rw [h3, abs_mul, abs_of_pos (inv_pos.2 hL'), inv_mul_le_iff₀ hL']
      have := hu k
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => ?_
      have h1 : |(x.pos k : ℝ) - y.pos k| ≤ 14 := by exact_mod_cast hd k
      have h2 := abs_sub_le (u k) (x.pos k) (y.pos k)
      have := hu k
      change |u k - (y.pos k : ℝ)| ≤ 15
      linarith
  have hr : ∀ u ∈ D, ‖u - ctr y‖ ≤ 15 := fun u hu => by
    have := hu.2; rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have pl : ∀ f, (fld P L hL).p l f = P.h⁻¹ * C2 l.pos (lv P L (y.lev + 1) f) := fun f => by
    change pn P L l f = _
    rw [pn_apply]; rfl
  have px : ∀ f, (fld P L hL).p x f = P.h⁻¹ * C2 x.pos (lv P L y.lev f) := fun f => by
    change pn P L x f = _
    rw [pn_apply, hlev]
  have hhi : 0 ≤ P.h⁻¹ := inv_nonneg.2 hh.le
  have hC0 : ∀ f, 0 ≤ C2 l.pos (lv P L (y.lev + 1) f) := fun f => apply_nonneg _ _
  have lin_bd : ∀ (c : Fin 3 → ℝ) (M : ℝ), 0 ≤ M → (∀ ν, |c ν| ≤ M) →
      C2 x.pos (∑ ν, c ν • crdF ν (y.pos ν)) ≤ 45 * M := by
    intro c M hM hcM
    have g1 : ∀ μ, pd μ (∑ ν, c ν • crdF ν (y.pos ν)) = cst (c μ) := fun μ => by
      ext u
      rw [map_sum]
      simp only [map_smul, pd_crd]
      fin_cases μ <;> simp [Fin.sum_univ_three]
    refine C2_le _ (by positivity) fun α hα u hu => ?_
    rcases pa_cases hα (∑ ν, c ν • crdF ν (y.pos ν)) with e | ⟨μ, e⟩ | ⟨μ, ν, e⟩ <;> rw [e]
    · have h1 : ((∑ ν, c ν • crdF ν (y.pos ν) : Sm) : E3 → ℝ) u = ∑ ν, c ν * (u ν - y.pos ν) := by
        simp [Fin.sum_univ_three]
      rw [h1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h2 : ∀ ν ∈ Finset.univ, |c ν * (u ν - y.pos ν)| ≤ M * 15 := fun ν _ => by
        rw [abs_mul]
        exact mul_le_mul (hcM ν) ((norm_le_pi_norm (u - ctr y) ν).trans (hr u (hxD hu))) (abs_nonneg _) hM
      refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; ring
    · rw [g1, cst_apply]; exact (hcM μ).trans (by linarith)
    · rw [g1, pd_cst]; change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  refine ⟨fun x' hx' => ?_, fun x' hx' ν => ?_, fun f => ?_, fun x' hx' f => ?_, fun x' hx' f => ?_⟩
  · rw [Finset.mem_singleton.1 hx', px]
    change P.h⁻¹ * C2 x.pos (lv P L y.lev (ulv P L y.lev (cst P.h))) ≤ 1
    rw [lv_ulv P L hL0]
    have : C2 x.pos (cst P.h) ≤ P.h := by
      refine C2_le _ hh.le fun α hα u hu => ?_
      rcases pa_cases hα (cst P.h) with e | ⟨μ, e⟩ | ⟨μ, ν, e⟩ <;> rw [e]
      · rw [cst_apply, abs_of_pos hh]
      · rw [pd_cst]; change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hh.le
      · rw [pd_cst, map_zero]; change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hh.le
    calc _ ≤ P.h⁻¹ * P.h := mul_le_mul_of_nonneg_left this hhi
      _ = 1 := inv_mul_cancel₀ hh.ne'
  · rw [Finset.mem_singleton.1 hx', px]
    change P.h⁻¹ * C2 x.pos (lv P L y.lev (ulv P L y.lev (P.h • crdF ν (y.pos ν)))) ≤ 15
    rw [lv_ulv P L hL0, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hh, ← mul_assoc,
      inv_mul_cancel₀ hh.ne', one_mul]
    refine C2_le _ (by norm_num) fun α hα u hu => ?_
    rcases pa_cases hα (crdF ν (y.pos ν)) with e | ⟨μ, e⟩ | ⟨μ, ν', e⟩ <;> rw [e]
    · exact (norm_le_pi_norm (u - ctr y) ν).trans (hr u (hxD hu))
    · rw [pd_crd, cst_apply]; split_ifs <;> norm_num
    · rw [pd_crd, pd_cst]; change |(0 : ℝ)| ≤ _; norm_num
  · rw [pl]
    change |P.h⁻¹ * (lv P L y.lev f : E3 → ℝ) (ctr y)| ≤ _
    rw [abs_mul, abs_of_nonneg hhi]
    calc _ ≤ P.h⁻¹ * (((L : ℝ) ^ P.dφ)⁻¹ * C2 l.pos (lv P L (y.lev + 1) f)) :=
          mul_le_mul_of_nonneg_left (lv_down P L hL0 y.lev f hyD.1).1 hhi
      _ = _ := by ring
  · rw [Finset.mem_singleton.1 hx', px, pl]
    have h1 : lv P L y.lev (∑ ν, (frm P L hL y).d ν f • (frm P L hL y).ξ ν) =
        ∑ ν, (pd ν (lv P L y.lev f) : E3 → ℝ) (ctr y) • crdF ν (y.pos ν) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change lv P L y.lev ((P.h⁻¹ * (pd ν (lv P L y.lev f) : E3 → ℝ) (ctr y)) •
        ulv P L y.lev (P.h • crdF ν (y.pos ν))) = _
      rw [map_smul, lv_ulv P L hL0, smul_smul]
      congr 1; field_simp
    rw [h1]
    calc _ ≤ P.h⁻¹ * (45 * (((L : ℝ) ^ P.dφ)⁻¹ * (L : ℝ)⁻¹ * C2 l.pos (lv P L (y.lev + 1) f))) := by
          refine mul_le_mul_of_nonneg_left (lin_bd _ _ ?_ fun ν => (lv_down P L hL0 y.lev f hyD.1).2.1 ν) hhi
          have := hC0 f; positivity
      _ = _ := by rw [div_eq_mul_inv]; ring
  · rw [Finset.mem_singleton.1 hx', px, pl]
    set G := lv P L y.lev f with hG
    have h1 : lv P L y.lev (f - ((frm P L hL y).e f • (frm P L hL y).one +
        ∑ ν, (frm P L hL y).d ν f • (frm P L hL y).ξ ν)) = G - aff G (ctr y) := by
      rw [map_sub, map_add, map_sum, aff]
      congr 2
      · change lv P L y.lev ((P.h⁻¹ * (G : E3 → ℝ) (ctr y)) • ulv P L y.lev (cst P.h)) = _
        rw [map_smul, lv_ulv P L hL0]
        ext u
        change P.h⁻¹ * (G : E3 → ℝ) (ctr y) * P.h = (G : E3 → ℝ) (ctr y) * 1
        field_simp
      · refine Finset.sum_congr rfl fun ν _ => ?_
        change lv P L y.lev ((P.h⁻¹ * (pd ν G : E3 → ℝ) (ctr y)) •
          ulv P L y.lev (P.h • crdF ν (y.pos ν))) = _
        rw [map_smul, lv_ulv P L hL0, smul_smul]
        change _ = (pd ν G : E3 → ℝ) (ctr y) • crdF ν (y.pos ν)
        congr 1; field_simp
    rw [h1]
    set m := ((L : ℝ) ^ P.dφ)⁻¹ * ((L : ℝ)⁻¹) ^ 2 * C2 l.pos (lv P L (y.lev + 1) f) with hm
    have hm0 : 0 ≤ m := by have := hC0 f; positivity
    have h2 : C2 x.pos (G - aff G (ctr y)) ≤ 2025 * m := by
      refine C2_le _ (by positivity) fun α hα u hu => ?_
      obtain ⟨t0, t1, t2⟩ := tay97 (G := G) hDc hyD hr hm0
        (fun u hu μ ν => (lv_down P L hL0 y.lev f hu.1).2.2 μ ν) (hxD hu)
      rcases pa_cases hα (G - aff G (ctr y)) with e | ⟨μ, e⟩ | ⟨μ, ν, e⟩ <;> rw [e]
      · exact t0
      · exact (t1 μ).trans (by linarith)
      · exact (t2 μ ν).trans (by linarith)
    calc _ ≤ P.h⁻¹ * (2025 * m) := mul_le_mul_of_nonneg_left h2 hhi
      _ = _ := by rw [hm, div_eq_mul_inv]; ring

end FC

end Flow

end ConformalPhi4
