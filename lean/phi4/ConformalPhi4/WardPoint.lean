import ConformalPhi4.WardOddSum
import ConformalPhi4.BMSInsertionJet

/-! 引理 9.7(d) 的几何。粗像可以包含多个块。 -/
open Finset
open scoped Pointwise
namespace ConformalPhi4.Flow.FC
open Tiling Step Fld ConformalPhi4.Lattice Cluster BMS Classical

variable (P : CPar) (L : ℕ)

/-- 以锚块中的任意点为坐标原点。 -/
noncomputable def pointFrame (hL : Odd L) (y : Blk) {z : E3} (hz : z ∈ cube y.pos) : Frame (fld P L hL) y where
  one := ulv P L y.lev (cst P.h)
  ξ ν := ulv P L y.lev (P.h • crdF ν (z ν))
  e := P.h⁻¹ • (evl z ∘ₗ lv P L y.lev)
  d ν := P.h⁻¹ • (evl z ∘ₗ pd ν ∘ₗ lv P L y.lev)
  e_meas := ((ev_meas_at _).comp (scl_meas _ _)).const_mul P.h⁻¹
  d_meas ν := ((ev_meas_at _).comp ((pd_meas ν).comp (scl_meas _ _))).const_mul P.h⁻¹
  e_le φ := by
    change |P.h⁻¹ * (lv P L y.lev φ : E3 → ℝ) z| ≤ pn P L y φ
    rw [pn_apply, abs_mul, abs_of_pos (inv_pos.2 (hpos P))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hpos P).le)
    have h1 := le_C2 (a := y.pos) (lv P L y.lev φ) (α := 0) (by simp) hz
    rwa [pa_zero] at h1
  d_le ν φ := by
    change |P.h⁻¹ * (pd ν (lv P L y.lev φ) : E3 → ℝ) z| ≤ pn P L y φ
    rw [pn_apply, abs_mul, abs_of_pos (inv_pos.2 (hpos P))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hpos P).le)
    have h1 := le_C2 (a := y.pos) (lv P L y.lev φ) (α := Pi.single ν 1) (by fin_cases ν <;> simp) hz
    rwa [pa_single] at h1
  e_one := by
    change P.h⁻¹ * (lv P L y.lev (ulv P L y.lev (cst P.h)) : E3 → ℝ) z = 1
    rw [lv_ulv P L hL.pos, cst_apply, inv_mul_cancel₀ (hpos P).ne']
  e_ξ ν := by
    change P.h⁻¹ * (lv P L y.lev (ulv P L y.lev (P.h • crdF ν (z ν))) : E3 → ℝ) z = 0
    rw [lv_ulv P L hL.pos]
    change P.h⁻¹ * (P.h * (z ν - z ν)) = 0
    rw [sub_self, mul_zero, mul_zero]
  d_one ν := by
    change P.h⁻¹ * (pd ν (lv P L y.lev (ulv P L y.lev (cst P.h))) : E3 → ℝ) z = 0
    rw [lv_ulv P L hL.pos, pd_cst]; exact mul_zero _
  d_ξ ν ν' := by
    change P.h⁻¹ * (pd ν (lv P L y.lev (ulv P L y.lev (P.h • crdF ν' (z ν')))) : E3 → ℝ) z = _
    rw [lv_ulv P L hL.pos, map_smul, pd_crd]
    change P.h⁻¹ * (P.h * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ (hpos P).ne', one_mul]; rfl


variable {P L} {hL : Odd L} {X : Finset Blk} {i : ℕ} {x y : Blk} {z u : E3}

lemma point_distance (hL : Odd L) (hc : IsPoly L i X) (h8 : X.card ≤ 8)
    (hy : y ∈ X) (hx : x ∈ X) (hz : z ∈ cube y.pos) (hu : u ∈ cube x.pos) : ‖u-z‖ ≤ 15 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => ?_
  have hm : |(x.pos k : ℝ) - y.pos k| ≤ 14 := by exact_mod_cast small_near hL.pos hc.1 h8 hc.2 hy hx k
  change |u k - z k| ≤ 15
  have h₁ := (mem_cube.mp hu) k
  have h₂ := (mem_cube.mp hz) k
  rw [abs_le] at hm h₁ h₂ ⊢
  constructor <;> linarith

lemma pointFrame_dirs (hL : Odd L) (hc : IsPoly L i X) (h8 : X.card ≤ 8)
    (hy : y ∈ X) (hz : z ∈ cube y.pos) (hx : x ∈ X) :
    let Fr := pointFrame P L hL y hz
    (fld P L hL).p x Fr.one ≤ 1 ∧ ∀ ν, (fld P L hL).p x (Fr.ξ ν) ≤ 15 := by
  have hh := hpos P
  have hl : x.lev = y.lev := (hc.2 x hx).trans (hc.2 y hy).symm
  have hp (φ) : (fld P L hL).p x φ = P.h⁻¹ * C2 x.pos (lv P L y.lev φ) := by
    change pn P L x φ = _
    rw [pn_apply, hl]
  constructor
  · rw [hp]
    change P.h⁻¹ * C2 x.pos (lv P L y.lev (ulv P L y.lev (cst P.h))) ≤ 1
    rw [lv_ulv P L hL.pos,inv_mul_le_iff₀ hh,mul_one]
    refine C2_le _ hh.le fun α hα u _ => ?_
    rcases pa_cases hα (cst P.h) with e | ⟨μ,e⟩ | ⟨μ,ν,e⟩ <;> rw [e]
    · rw [cst_apply,abs_of_pos hh]
    · rw [pd_cst]; change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hh.le
    · rw [pd_cst,map_zero]; change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact hh.le
  · intro ν
    rw [hp]
    change P.h⁻¹ * C2 x.pos (lv P L y.lev (ulv P L y.lev (P.h • crdF ν (z ν)))) ≤ 15
    rw [lv_ulv P L hL.pos,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos hh,inv_mul_cancel_left₀ hh.ne']
    refine C2_le _ (by norm_num) fun α hα u hu => ?_
    rcases pa_cases hα (crdF ν (z ν)) with e | ⟨μ,e⟩ | ⟨μ,ν',e⟩ <;> rw [e]
    · exact (norm_le_pi_norm (u-z) ν).trans (point_distance hL hc h8 hy hx hz hu)
    · rw [pd_crd,cst_apply]; split <;> norm_num
    · rw [pd_crd,pd_cst]; change |(0:ℝ)| ≤ _; norm_num

/-- 细层两点缩放后位于接触的粗块中，利用公共点分两段。 -/
lemma point_difference (hL : Odd L) (hl : 180 ≤ L) (hc : IsPoly L i X) (h8 : X.card ≤ 8)
    (hy : y ∈ X) (hx : x ∈ X) (hz : z ∈ cube y.pos) (hu : u ∈ cube x.pos)
    {f : Sm} {R : ℝ} (hr : 0 ≤ R)
    (hf : ∀ a ∈ X, C2 (up (L := L) a).pos (lv P L (i+1) f) ≤ R) :
    |(lv P L i f : E3 → ℝ) u - (lv P L i f : E3 → ℝ) z| ≤
      ((L:ℝ)^P.dφ)⁻¹ * (90/L) * R := by
  have hl₀ : (0:ℝ) < L := by exact_mod_cast hL.pos
  have hp := Real.rpow_pos_of_pos hl₀ P.dφ
  have ht (k) : |(up (L := L) x).pos k - (up (L := L) y).pos k| ≤ 1 :=
    par_near (by omega : (0:ℤ) < L) ((small_near hL.pos hc.1 h8 hc.2 hy hx k).trans (by omega))
  have hx' := shrink_cube hL x (show (L:ℝ)⁻¹ • u ∈ (L:ℝ)⁻¹ • cube x.pos from ⟨u,hu,rfl⟩)
  have hy' := shrink_cube hL y (show (L:ℝ)⁻¹ • z ∈ (L:ℝ)⁻¹ • cube y.pos from ⟨z,hz,rfl⟩)
  obtain ⟨v,hv,huv,hvz⟩ := mid_pt ht hx' hy'
  have hd : ‖(L:ℝ)⁻¹ • u - (L:ℝ)⁻¹ • z‖ ≤ (L:ℝ)⁻¹ * 15 := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl₀)]
    exact mul_le_mul_of_nonneg_left (point_distance hL hc h8 hy hx hz hu) (by positivity)
  let ψ := lv P L (i+1) f
  have h₁ := (C2_lip ψ hx' hv.1).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hf x hx) (by norm_num)) (huv.trans hd) (norm_nonneg _) (by positivity))
  have h₂ := (C2_lip ψ hv.2 hy').trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hf y hy) (by norm_num)) (hvz.trans hd) (norm_nonneg _) (by positivity))
  have h := (abs_sub_le ((ψ : E3 → ℝ) ((L:ℝ)⁻¹ • u)) ((ψ : E3 → ℝ) v)
    ((ψ : E3 → ℝ) ((L:ℝ)⁻¹ • z))).trans (add_le_add h₁ h₂)
  unfold ψ at h
  simp only [lv_succ P L hL.pos i, scl_apply, smul_inv_smul₀ hl₀.ne', ← mul_sub,
    abs_mul,abs_of_pos hp] at h
  rw [mul_assoc, le_inv_mul_iff₀ hp]
  exact h.trans_eq (by ring)

theorem pointFrame_scale (hL : Odd L) (hl : 180 ≤ L) (hc : IsPoly L i X) (h8 : X.card ≤ 8)
    (hy : y ∈ X) (hz : z ∈ cube y.pos) {f : Sm} {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ l ∈ X.image (up (L := L)), (fld P L hL).p l f ≤ M) :
    let Fr := pointFrame P L hL y hz
    Fld.Dec (fld P L hL) X Fr.one (fun _ => 0) ((L:ℝ)^P.dφ)⁻¹ (Real.sqrt (90/L)) M f := by
  intro Fr
  have hh := hpos P
  have hl₀ : (0:ℝ) < L := by exact_mod_cast hL.pos
  have hl₁ : (1:ℝ) ≤ L := by exact_mod_cast hL.pos
  have hp := Real.rpow_pos_of_pos hl₀ P.dφ
  have hfn (x) (hx : x ∈ X) : C2 (up (L := L) x).pos (lv P L (i+1) f) ≤ P.h*M := by
    have h : pn P L (up (L := L) x) f ≤ M := hf _ (mem_image_of_mem _ hx)
    rw [pn_apply, up, hc.2 x hx,inv_mul_le_iff₀ hh] at h
    exact h
  refine ⟨Fr.e f,fun _ => 0,f-Fr.e f • Fr.one,by simp,?_,fun x hx => ?_,fun x hx => ?_⟩
  · change |P.h⁻¹ * (lv P L y.lev f : E3 → ℝ) z| ≤ _
    rw [hc.2 y hy,abs_mul,abs_of_pos (inv_pos.mpr hh),inv_mul_le_iff₀ hh]
    have hy' := shrink_cube hL y (show (L:ℝ)⁻¹ • z ∈ (L:ℝ)⁻¹ • cube y.pos from ⟨z,hz,rfl⟩)
    exact (lv_down P L hL.pos i f hy').1.trans
      ((mul_le_mul_of_nonneg_left (hfn _ hy) (inv_pos.mpr hp).le).trans_eq (by ring))
  · simp only [zero_smul,sum_const_zero,map_zero]; positivity
  · change pn P L x _ ≤ _
    rw [pn_apply,hc.2 x hx,inv_mul_le_iff₀ hh, Real.sq_sqrt (by positivity),map_sub,map_smul]
    have hcst : Fr.e f • lv P L i Fr.one = cst ((lv P L i f : E3 → ℝ) z) := by
      change (P.h⁻¹ * (lv P L y.lev f : E3 → ℝ) z) • lv P L i (ulv P L y.lev (cst P.h)) = _
      rw [hc.2 y hy,lv_ulv P L hL.pos]
      ext u
      change P.h⁻¹ * _ * P.h = _
      rw [mul_right_comm,inv_mul_cancel₀ hh.ne',one_mul,cst_apply]
    rw [hcst]
    refine C2_le _ (by positivity) fun α hα u hu => ?_
    have hx' := shrink_cube hL x (show (L:ℝ)⁻¹ • u ∈ (L:ℝ)⁻¹ • cube x.pos from ⟨u,hu,rfl⟩)
    have hlim := (lv_down P L hL.pos i f hx').2
    have hbound : ((L:ℝ)^P.dφ)⁻¹ * (L:ℝ)⁻¹ * (P.h*M) ≤ P.h * (((L:ℝ)^P.dφ)⁻¹ * (90/L) * M) := by
      rw [div_eq_mul_inv]
      linarith only [show 0 ≤ ((L:ℝ)^P.dφ)⁻¹ * (L:ℝ)⁻¹ * (P.h*M) by positivity]
    rcases pa_cases hα (lv P L i f - cst ((lv P L i f : E3 → ℝ) z)) with e | ⟨μ,e⟩ | ⟨μ,ν,e⟩ <;> rw [e]
    · exact (point_difference hL hl hc h8 hy hx hz hu (by positivity) hfn).trans_eq (by ring)
    · rw [map_sub,pd_cst,sub_zero]
      exact (hlim.1 μ).trans ((mul_le_mul_of_nonneg_left (hfn _ hx) (by positivity)).trans hbound)
    · rw [map_sub,pd_cst,sub_zero]
      refine (hlim.2 μ ν).trans (le_trans ?_ hbound)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (by have := inv_le_one_of_one_le₀ hl₁; nlinarith [inv_pos.mpr hl₀]) (by positivity))
        (hfn _ hx) (apply_nonneg _ _) (by positivity)

end ConformalPhi4.Flow.FC
