/-
揭示算法的条件配分函数 `Zm` 等于可变尺度的配分函数 `Zi`（逐层积分）。
-/
import ConformalPhi4.NoiseInst

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Reveal Tiling ConformalPhi4.Lattice

open Classical in
section

/-! ### 一层 -/

variable (D : CD) {L : ℕ}

lemma updF {C : Type*} [DecidableEq C] (σ : C → Yc) (T : Finset C) (y : ∀ _ : T, Yc) (c : T) : Function.updateFinset σ T y c.1 = y c := by
  simp [Function.updateFinset]

/-- 一层胞腔的部分积分等于对独立的白噪声的积分。 -/
theorem layer {C : Type*} [Fintype C] [DecidableEq C] (e : C → Blk) {T : Finset C} {i : ℕ} (hT : ∀ c ∈ T, (e c).lev = i) (he : Set.InjOn e T) {F : Sm → ℝ≥0∞} (hF : Measurable F) (b : Sm)
    (σ : C → Yc) : (∫⋯∫⁻_T, (fun τ => F (∑ c ∈ T, D.Ic L (e c) (τ c).1 + b)) ∂fun _ => γY) σ =
      ∫⁻ u, F (∑ a ∈ T.image (fun c => (e c).pos), D.Ic L ⟨i, a⟩ (u a) + b) ∂(Measure.infinitePi fun _ : Pos => stdγ ℕ) := by
  -- 共同的有限维空间
  set H : (T → Xc) → ℝ≥0∞ := fun x => F (∑ c : T, D.Ic L (e c.1) (x c) + b) with hH
  have hHm : Measurable H := hF.comp ((Finset.measurable_sum _ fun c _ => (D.Ic_meas _).comp (measurable_pi_apply c)).add_const _)
  have h1 : (∫⋯∫⁻_T, (fun τ => F (∑ c ∈ T, D.Ic L (e c) (τ c).1 + b)) ∂fun _ => γY) σ = ∫⁻ x, H x ∂(Measure.pi fun _ : T => stdγ ℕ) := by
    have hp : MeasurePreserving (fun (y : T → Yc) c => (y c).1) (Measure.pi fun _ : T => γY) (Measure.pi fun _ : T => stdγ ℕ) :=
      measurePreserving_pi _ _ fun _ => measurePreserving_fst
    rw [← hp.lintegral_comp hHm]
    unfold lmarginal
    refine lintegral_congr fun y => ?_
    simp only [hH]
    congr 2
    rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun c _ => by rw [updF σ T y c]
  have hinj : Function.Injective fun c : T => (e c.1).pos := fun c c' h => by
    refine Subtype.ext (he c.2 c'.2 (Blk.ext ?_ h))
    rw [hT _ c.2, hT _ c'.2]
  have h2 : ∫⁻ u, F (∑ a ∈ T.image (fun c => (e c).pos), D.Ic L ⟨i, a⟩ (u a) + b) ∂(Measure.infinitePi fun _ : Pos => stdγ ℕ) = ∫⁻ x, H x ∂(Measure.pi fun _ : T => stdγ ℕ) := by
    have hm : Measurable fun (u : Pos → Xc) (c : T) => u (e c.1).pos := measurable_pi_iff.2 fun c => measurable_pi_apply _
    have hind : iIndepFun (fun (c : T) (u : Pos → Xc) => u (e c.1).pos) (Measure.infinitePi fun _ : Pos => stdγ ℕ) :=
      (iIndepFun_infinitePi (P := fun _ : Pos => stdγ ℕ) (X := fun _ x => x) fun _ => measurable_id).precomp hinj
    have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun c : T => (measurable_pi_apply (X := fun _ : Pos => Xc) (e c.1).pos).aemeasurable)).1 hind
    have hev : ∀ c : T, (Measure.infinitePi fun _ : Pos => stdγ ℕ).map (fun u : Pos → Xc => u (e c.1).pos) = stdγ ℕ := fun c =>
      (measurePreserving_eval_infinitePi (fun _ : Pos => stdγ ℕ) (e c.1).pos).map_eq
    simp only [hev] at hmap
    rw [← hmap, lintegral_map hHm hm]
    refine lintegral_congr fun u => ?_
    simp only [hH]
    congr 2
    rw [Finset.sum_image fun c hc c' hc' h => he hc hc' (Blk.ext (by rw [hT _ hc, hT _ hc']) h), ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun c _ => by
      have : (⟨i, (e c.1).pos⟩ : Blk) = e c.1 := Blk.ext (hT _ c.2).symm rfl
      rw [this]
  rw [h1, h2]

/-! ### 逐层积分 -/

/-- 从 `G` 出发逐层积分，第 `i` 层对胞腔 `S i` 的噪声积分。 -/
noncomputable def Zg (L : ℕ) (S : ℕ → Finset Pos) (G : Sm → ℝ) : ℕ → Sm → ℝ
  | 0, φ => G φ
  | i + 1, φ => ∫ u, Zg L S G i (∑ a ∈ S i, D.Ic L ⟨i, a⟩ (u a) + φ) ∂(Measure.infinitePi fun _ : Pos => stdγ ℕ)

variable {S : ℕ → Finset Pos} {G : Sm → ℝ}

lemma fs_meas' (i : ℕ) (T : Finset Pos) : Measurable fun u : Pos → Xc => ∑ a ∈ T, D.Ic L ⟨i, a⟩ (u a) :=
  Finset.measurable_sum _ fun a _ => (D.Ic_meas _).comp (measurable_pi_apply a)

lemma Zg_meas (hG : Measurable G) : ∀ i, Measurable (Zg D L S G i)
  | 0 => hG
  | i + 1 => by
    have h : StronglyMeasurable fun q : Sm × (Pos → Xc) => Zg D L S G i (∑ a ∈ S i, D.Ic L ⟨i, a⟩ (q.2 a) + q.1) :=
      ((Zg_meas hG i).comp (((fs_meas' D i (S i)).comp measurable_snd).add measurable_fst)).stronglyMeasurable
    exact (h.integral_prod_right' (ν := Measure.infinitePi fun _ : Pos => stdγ ℕ)).measurable

lemma Zg_abs (hG : Measurable G) {M : ℝ} (hM : ∀ φ, |G φ| ≤ M) : ∀ i φ, |Zg D L S G i φ| ≤ M
  | 0, φ => hM φ
  | i + 1, φ => by
    refine (abs_integral_le_integral_abs).trans ?_
    have hi : Integrable (fun u : Pos → Xc => |Zg D L S G i (∑ a ∈ S i, D.Ic L ⟨i, a⟩ (u a) + φ)|) (Measure.infinitePi fun _ : Pos => stdγ ℕ) :=
      Integrable.of_bound (((Zg_meas D hG i).comp ((fs_meas' D i (S i)).add_const φ)).norm).aestronglyMeasurable M (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_abs]; exact Zg_abs hG hM i _)
    refine (integral_mono hi (integrable_const M) fun u => Zg_abs hG hM i _).trans (by simp)

lemma Zg_nonneg (hG : ∀ φ, 0 ≤ G φ) : ∀ i φ, 0 ≤ Zg D L S G i φ
  | 0, φ => hG φ
  | i + 1, _ => integral_nonneg fun _ => Zg_nonneg hG i _

lemma Zg_int (hG : Measurable G) {M : ℝ} (hM : ∀ φ, |G φ| ≤ M) (i : ℕ) (φ : Sm) :
    Integrable (fun u : Pos → Xc => Zg D L S G i (∑ a ∈ S i, D.Ic L ⟨i, a⟩ (u a) + φ)) (Measure.infinitePi fun _ : Pos => stdγ ℕ) :=
  Integrable.of_bound ((Zg_meas D hG i).comp ((fs_meas' D i (S i)).add_const φ)).aestronglyMeasurable M (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs]; exact Zg_abs D hG hM i _)

/-- 线性。 -/
lemma Zg_add {G' : Sm → ℝ} (hG : Measurable G) {M : ℝ} (hM : ∀ φ, |G φ| ≤ M) (hG' : Measurable G') {M' : ℝ} (hM' : ∀ φ, |G' φ| ≤ M') (a b : ℝ) :
    ∀ i φ, Zg D L S (fun φ => a * G φ + b * G' φ) i φ = a * Zg D L S G i φ + b * Zg D L S G' i φ
  | 0, _ => rfl
  | i + 1, φ => by
    simp only [Zg]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((Zg_int D hG hM i φ).const_mul a) ((Zg_int D hG' hM' i φ).const_mul b)]
    exact integral_congr_ae (ae_of_all _ fun u => Zg_add hG hM hG' hM' a b i _)

variable {C : Type*} [Fintype C] [DecidableEq C] (e : C → Blk) (V : Finset C)

/-- 层 `< i` 的未揭示胞腔。 -/
noncomputable def low (i : ℕ) : Finset C := V.filter fun c => (e c).lev < i

/-- 第 `i` 层的未揭示胞腔的位置。 -/
noncomputable def Sl (i : ℕ) : Finset Pos := (V.filter fun c => (e c).lev = i).image fun c => (e c).pos

/-- **逐层 Fubini。** -/
theorem multi (he : Function.Injective e) (hG : Measurable G) (hG0 : ∀ φ, 0 ≤ G φ) {M : ℝ} (hM : ∀ φ, |G φ| ≤ M) (b : Sm) : ∀ (i : ℕ) (σ : C → Yc),
    (∫⋯∫⁻_low e V i, (fun τ => ENNReal.ofReal (G (b + ∑ c, D.Ic L (e c) (τ c).1))) ∂fun _ => γY) σ =
      ENNReal.ofReal (Zg D L (Sl e V) G i (b + ∑ c ∈ (low e V i)ᶜ, D.Ic L (e c) (σ c).1))
  | 0, σ => by
    have h0 : low e V 0 = ∅ := by simp [low]
    rw [h0, lmarginal_empty, Finset.compl_empty]; rfl
  | i + 1, σ => by
    set T := V.filter fun c => (e c).lev = i with hT
    have h1 : low e V (i + 1) = T ∪ low e V i := by
      ext c; simp only [low, hT, Finset.mem_filter, Finset.mem_union, Nat.lt_succ_iff_lt_or_eq]; tauto
    have hd : Disjoint T (low e V i) := by
      rw [Finset.disjoint_left]; intro c h2 h3
      have := (Finset.mem_filter.1 h2).2; have := (Finset.mem_filter.1 h3).2; omega
    have hsm : Measurable fun τ : C → Yc => b + ∑ c, D.Ic L (e c) (τ c).1 :=
      (Finset.measurable_sum _ fun c _ => (D.Ic_meas _).comp (measurable_pi_apply c).fst).const_add _
    have hsm' : Measurable fun τ : C → Yc => ENNReal.ofReal (G (b + ∑ c, D.Ic L (e c) (τ c).1)) := (hG.comp hsm).ennreal_ofReal
    rw [h1, lmarginal_union _ _ hsm' hd]
    rw [show (∫⋯∫⁻_low e V i, (fun τ : C → Yc => ENNReal.ofReal (G (b + ∑ c, D.Ic L (e c) (τ c).1))) ∂fun _ => γY) = _ from funext (multi he hG hG0 hM b i)]
    set b' := b + ∑ c ∈ (T ∪ low e V i)ᶜ, D.Ic L (e c) (σ c).1 with hb'
    have h2 : (∫⋯∫⁻_T, (fun τ => ENNReal.ofReal (Zg D L (Sl e V) G i (b + ∑ c ∈ (low e V i)ᶜ, D.Ic L (e c) (τ c).1))) ∂fun _ => γY) σ =
        (∫⋯∫⁻_T, (fun τ => ENNReal.ofReal (Zg D L (Sl e V) G i (∑ c ∈ T, D.Ic L (e c) (τ c).1 + b'))) ∂fun _ => γY) σ := by
      unfold lmarginal
      refine lintegral_congr fun y => ?_
      beta_reduce
      congr 2
      have h3 : (low e V i)ᶜ = T ∪ (T ∪ low e V i)ᶜ := by
        ext c
        have h7 : c ∈ T → c ∉ low e V i := fun h => Finset.disjoint_left.1 hd h
        simp only [Finset.mem_compl, Finset.mem_union]; tauto
      have h4 : Disjoint T (T ∪ low e V i)ᶜ := by
        rw [Finset.disjoint_left]; intro c h5 h6; exact Finset.mem_compl.1 h6 (Finset.mem_union_left _ h5)
      rw [h3, Finset.sum_union h4, hb']
      have h5 : ∑ c ∈ (T ∪ low e V i)ᶜ, D.Ic L (e c) (Function.updateFinset σ T y c).1 = ∑ c ∈ (T ∪ low e V i)ᶜ, D.Ic L (e c) (σ c).1 :=
        Finset.sum_congr rfl fun c hc => by
          have : c ∉ T := fun h => Finset.mem_compl.1 hc (Finset.mem_union_left _ h)
          simp [Function.updateFinset, this]
      rw [h5]; abel
    rw [h2, layer D e (i := i) (fun c hc => (Finset.mem_filter.1 hc).2) he.injOn (F := fun f => ENNReal.ofReal (Zg D L (Sl e V) G i f)) (Zg_meas D hG i).ennreal_ofReal b' σ]
    rw [Zg, ofReal_integral_eq_lintegral_ofReal (Zg_int D hG hM i b') (ae_of_all _ fun _ => Zg_nonneg D hG0 i _)]
    rfl

end

end FC

end Flow

end ConformalPhi4
