/-
`ln Ξ_Λ = ∑_Y j_Y` 的每一项：支在连通的 `Y` 上，射流的界，钉住求和。
-/
import ConformalPhi4.GasLog
import ConformalPhi4.ActBound

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace GasLog

open Polymer Cluster Extraction Step Jet IterDiff ActBound

open Classical in
section

variable {ι : Type*} {T : ι → ι → Prop} {Λ : Finset ι} {D : ℕ} {ζ : Finset ι → ℝ} {θ ρ : ℝ}

/-- `j_Y = ∑_{S ⊆ Y} (-1)^{|Y ∖ S|} ln Ξ_S`。 -/
noncomputable def jj (T : ι → ι → Prop) (a : Finset ι → ℝ) (Y : Finset ι) : ℝ :=
  ∑ S ∈ Y.powerset, (-1) ^ (Y \ S).card * Real.log (Xi T a S)

/-- `∑_{Y ⊆ Λ} j_Y = ln Ξ_Λ`。 -/
theorem sum_jj (a : Finset ι → ℝ) (X : Finset ι) :
    ∑ Y ∈ X.powerset, jj T a Y = Real.log (Xi T a X) := moebius (fun S => Real.log (Xi T a S)) X

/-- `j_Y = 0`，若 `Y` 含一个不进入聚合物的块。 -/
lemma jj_zero_of (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) {a : Finset ι → ℝ}
    {Y : Finset ι} {b : ι} (hb : b ∈ Y) (h : ∀ Z ⊆ Y, b ∈ Z → a Z = 0) : jj T a Y = 0 := by
  refine alt_indep (g := fun S => Real.log (Xi T a S)) hb fun S hS => ?_
  have h1 : ∀ S ⊆ Y, Xi T a S = Xi T (fun Z => if Z ⊆ Y then a Z else 0) S := fun S hS =>
    sum_congr rfl fun 𝒴 h𝒴 => prod_congr rfl fun Z hZ => by
      have h2 := ((mem_fams.1 h𝒴).1 Z hZ).trans hS
      simp only [if_pos h2]
  rw [h1 S hS, h1 _ ((erase_subset _ _).trans hS), Xi_erase_of_zero hrefl hsymm fun Z hbZ => ?_]
  split_ifs with h2
  · exact h Z h2 hbZ
  · rfl

/-- `j_Y = 0`，若 `Y` 不连通（活动度支在连通的聚合物上，`Ξ > 0`）。 -/
lemma jj_zero_nonconn (hrefl : ∀ x, T x x) (hsymm : ∀ x y, T x y → T y x) {a : Finset ι → ℝ}
    (ha : ∀ Z, ¬ Conn T Z → a Z = 0) {Y : Finset ι} (hpos : ∀ S ⊆ Y, 0 < Xi T a S)
    (hY : ¬ Conn T Y) : jj T a Y = 0 := by
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simp [jj, Xi_empty]
  -- 分成两个不接触的部分
  obtain ⟨A, hA, hAne, hcl, hAY⟩ : ∃ A ⊆ Y, A.Nonempty ∧ Closed T Y A ∧ A ≠ Y := by
    by_contra h
    push Not at h
    exact hY ⟨hne, fun A h1 h2 h3 => h A h1 h2 h3⟩
  set B := Y \ A with hB
  have hAB : Apart T A B := fun x hx y hy =>
    hcl x hx y (Finset.mem_sdiff.1 hy).1 (Finset.mem_sdiff.1 hy).2
  obtain ⟨b, hb⟩ : B.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h1
    exact hAY (subset_antisymm hA (sdiff_eq_empty_iff_subset.1 h1))
  obtain ⟨c, hc⟩ := hAne
  have hAY' : A ∪ B = Y := union_sdiff_of_subset hA
  have hlog : ∀ S ⊆ Y, Real.log (Xi T a S) =
      Real.log (Xi T a (S ∩ A)) + Real.log (Xi T a (S ∩ B)) := by
    intro S hS
    have h1 : S = (S ∩ A) ∪ (S ∩ B) := by
      rw [← inter_union_distrib_left, hAY', inter_eq_left.2 hS]
    have h2 := Xi_mul hrefl hsymm ha (S ∩ A) (S ∩ B)
      (apart_mono inter_subset_right inter_subset_right hAB)
    rw [← h1] at h2
    rw [h2, Real.log_mul (hpos _ (inter_subset_left.trans hS)).ne'
      (hpos _ (inter_subset_left.trans hS)).ne']
  have hdis := apart_disjoint hrefl hAB
  have hbY := (Finset.mem_sdiff.1 hb).1
  have h1 : ∑ S ∈ Y.powerset, (-1 : ℝ) ^ (Y \ S).card * Real.log (Xi T a (S ∩ A)) = 0 :=
    alt_indep hbY fun S _ => by
      congr 2
      ext x; simp only [mem_inter, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h =>
        ⟨⟨fun he => disjoint_left.1 hdis (he ▸ h.2) hb, h.1⟩, h.2⟩⟩
  have h2 : ∑ S ∈ Y.powerset, (-1 : ℝ) ^ (Y \ S).card * Real.log (Xi T a (S ∩ B)) = 0 :=
    alt_indep (hA hc) fun S _ => by
      congr 2
      ext x; simp only [mem_inter, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h =>
        ⟨⟨fun he => disjoint_left.1 hdis hc (he ▸ h.2), h.1⟩, h.2⟩⟩
  calc jj T a Y = ∑ S ∈ Y.powerset, ((-1 : ℝ) ^ (Y \ S).card * Real.log (Xi T a (S ∩ A)) +
        (-1) ^ (Y \ S).card * Real.log (Xi T a (S ∩ B))) :=
        sum_congr rfl fun S hS => by rw [hlog S (mem_powerset.1 hS), mul_add]
    _ = 0 := by rw [sum_add_distrib, h1, h2, add_zero]

/-! ### 实值的情形 -/

lemma Xi_ofReal (a : Finset ι → ℝ) (X : Finset ι) :
    ((Xi T a X : ℝ) : ℂ) = Xi T (fun Y => ((a Y : ℝ) : ℂ)) X := by
  unfold Xi; push_cast; rfl

/-- 块权取示性函数，就是限制区域。 -/
lemma Xi_ind (z : Finset ι → ℂ) (S X : Finset ι) :
    Xi T (fun Y => (∏ x ∈ Y, ind S x) * z Y) X = Xi T z (X ∩ S) := by
  have h1 : (fams T X).filter (fun 𝒴 => ∀ Y ∈ 𝒴, Y ⊆ S) = fams T (X ∩ S) := by
    ext 𝒴
    simp only [mem_filter, mem_fams, subset_inter_iff]
    exact ⟨fun h => ⟨fun Y hY => ⟨h.1.1 Y hY, h.2 Y hY⟩, h.1.2⟩,
      fun h => ⟨⟨fun Y hY => (h.1 Y hY).1, h.2⟩, fun Y hY => (h.1 Y hY).2⟩⟩
  rw [Xi, Xi, ← h1, sum_filter]
  refine sum_congr rfl fun 𝒴 _ => ?_
  split_ifs with h
  · refine prod_congr rfl fun Y hY => ?_
    rw [prod_eq_one fun x hx => ?_, one_mul]
    rw [ind, if_pos (h Y hY hx)]
  · push Not at h
    obtain ⟨Y, hY, hYS⟩ := h
    obtain ⟨x, hx, hxS⟩ := not_subset.1 hYS
    refine prod_eq_zero hY ?_
    rw [prod_eq_zero hx (by rw [ind, if_neg hxS]), zero_mul]

lemma Lg_real (x : Finset ι → ℝ) (hx : ∀ X, 0 < x X) : ∀ l : List ι,
    Lg (fun X => ((x X : ℝ) : ℂ)) l = ((Real.log (x l.toFinset) - Real.log (x ∅) : ℝ) : ℂ)
  | [] => by simp [Lg]
  | b :: l => by
    rw [Lg, Lg_real x hx l, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← Complex.ofReal_log (mul_pos (hx _) (inv_pos.2 (hx _))).le, ← Complex.ofReal_add,
      Real.log_mul (hx _).ne' (inv_pos.2 (hx _)).ne', Real.log_inv]
    congr 1; ring

variable {a : Finset ι → ℝ → ℝ}

lemma one_ind_le {ρ : ℝ} (hρ : 1 < ρ) (S : Finset ι) (x : ι) : ‖ind S x‖ ≤ ρ := by
  unfold ind; split_ifs
  · rw [norm_one]; exact hρ.le
  · rw [norm_zero]; linarith

/-- 正性。 -/
lemma Xi_pos (h : HypR T Λ D (fun Y s => ((a Y s : ℝ) : ℂ)) ζ θ ρ) (X : Finset ι) :
    X ⊆ Λ → 0 < Xi T (fun Y => a Y 0) X := by
  have hH : Hyp T Λ D (fun Y s => ((a Y s : ℝ) : ℂ)) ζ θ := by
    refine ⟨h.refl, h.symm, h.deg, h.d2, h.bd, fun b hb => le_trans (sum_le_sum fun Y hY => ?_)
      (h.sum b hb), h.θ_le⟩
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _)
      ((J_nonneg _ _).trans (h.bd Y (mem_powerset.1 (mem_filter.1 hY).1)))
    exact le_mul_of_one_le_left (by positivity) h.ρ_gt.le
  induction X using Finset.induction_on with
  | empty => intro _; rw [Xi_empty]; exact one_pos
  | insert b X hb ih =>
    intro hX
    have h1 := ih fun x hx => hX (mem_insert_of_mem hx)
    have h2 := (good hH (insert b X) hX).2 b (mem_insert_self _ _)
    rw [erase_insert hb] at h2
    have h3 := (norm_le_J _ _).trans h2
    have h4 : ∀ X, Xs T (fun Y s => ((a Y s : ℝ) : ℂ)) X 0 = ((Xi T (fun Y => a Y 0) X : ℝ) : ℂ) :=
      fun X => (Xi_ofReal _ _).symm
    rw [h4, h4, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
    have h5 := (abs_le.1 (h3.trans h.θ_le)).1
    have h6 : 0 < Xi T (fun Y => a Y 0) (insert b X) * (Xi T (fun Y => a Y 0) X)⁻¹ := by linarith
    exact (pos_iff_pos_of_mul_pos h6).2 (inv_pos.2 h1)

/-- **一项的界。** -/
theorem jj_bound (h : HypR T Λ D (fun Y s => ((a Y s : ℝ) : ℂ)) ζ θ ρ) {Y : Finset ι} (hY : Y ⊆ Λ) :
    D2at (fun s => ((jj T (fun Z => a Z s) Y : ℝ) : ℂ)) 0 ∧
      J (fun s => ((jj T (fun Z => a Z s) Y : ℝ) : ℂ)) 0 ≤ 6 * θ * Y.card * (2 / ρ) ^ Y.card := by
  set z : Finset ι → ℝ → ℂ := fun Y s => ((a Y s : ℝ) : ℂ) with hz
  set l := Y.toList with hl
  have hlY : l.toFinset = Y := toList_toFinset Y
  have hn : l.Nodup := nodup_toList Y
  have hlen : l.length = Y.card := length_toList Y
  set H : (ι → ℂ) → ℝ → ℂ := fun lam s => Lg (fun X => Xs T (wl lam z) X s) l with hH
  -- 正性在 `0` 附近成立
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ X ∈ Λ.powerset, 0 < Xi T (fun Z => a Z s) X := by
    refine (Filter.eventually_all_finset _).2 fun X hX => ?_
    have h1 : ContinuousAt (fun s => Xi T (fun Z => a Z s) X) 0 := by
      have h2 : ContinuousAt (fun s => (Xs T z X s).re) 0 :=
        Complex.continuous_re.continuousAt.comp (Xs_d2 h.d2 X).diff.continuousAt
      refine h2.congr (Eventually.of_forall fun s => ?_)
      show (Xs T z X s).re = _
      have h3 : Xs T z X s = ((Xi T (fun Z => a Z s) X : ℝ) : ℂ) := (Xi_ofReal _ _).symm
      rw [h3, Complex.ofReal_re]
    exact h1.eventually_const_lt (Xi_pos h X (mem_powerset.1 hX))
  have hkey : (fun s => ((jj T (fun Z => a Z s) Y : ℝ) : ℂ)) =ᶠ[𝓝 0]
      fun s => ∑ S ∈ Y.powerset, (-1) ^ (Y \ S).card * H (ind S) s := by
    filter_upwards [hpos] with s hs
    rw [jj]; push_cast
    refine sum_congr rfl fun S hS => ?_
    congr 1
    have hSY := mem_powerset.1 hS
    have h1 : ∀ X, Xs T (wl (ind S) z) X s = ((Xi T (fun Z => a Z s) (X ∩ S) : ℝ) : ℂ) := by
      intro X
      rw [Xi_ofReal, ← Xi_ind]; rfl
    have h2 : ∀ X, 0 < Xi T (fun Z => a Z s) (X ∩ S) := fun X =>
      hs _ (mem_powerset.2 (inter_subset_right.trans (hSY.trans hY)))
    show _ = Lg (fun X => Xs T (wl (ind S) z) X s) l
    simp only [h1]
    rw [Lg_real (fun X => Xi T (fun Z => a Z s) (X ∩ S)) h2 l, hlY, inter_eq_right.2 hSY,
      empty_inter, Xi_empty, Real.log_one, sub_zero, Complex.ofReal_log (hs _ (mem_powerset.2
        (hSY.trans hY))).le]
  have hHd : ∀ S : Finset ι, D2at (H (ind S)) 0 := fun S =>
    (Lg_props (h.weight (one_ind_le h.ρ_gt S)) l hn (hlY ▸ hY)).1
  obtain ⟨a0, a1, a2⟩ := Lg_AnB h hn (hlY ▸ hY)
  have b0 := norm_alt_le h.ρ_gt Y a0
  have b1 := norm_alt_le h.ρ_gt Y a1
  have b2 := norm_alt_le h.ρ_gt Y a2
  have hdsum : D2at (fun s => ∑ S ∈ Y.powerset, (-1) ^ (Y \ S).card * H (ind S) s) 0 :=
    D2at.sum _ fun S _ => (d2at_const _ _).mul (hHd S)
  refine ⟨hdsum.of_eventuallyEq hkey, ?_⟩
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ S ∈ Y.powerset, DifferentiableAt ℝ (H (ind S)) r :=
    (Filter.eventually_all_finset _).2 fun S _ => (hHd _).1
  have c1 : (deriv fun r => ∑ S ∈ Y.powerset, (-1) ^ (Y \ S).card * H (ind S) r) =ᶠ[𝓝 0]
      fun r => ∑ S ∈ Y.powerset, (-1) ^ (Y \ S).card * deriv (H (ind S)) r := by
    filter_upwards [hev] with r h3
    exact (HasDerivAt.fun_sum fun S hS => (h3 S hS).hasDerivAt.const_mul _).deriv
  have c2 : deriv (deriv fun r => ∑ S ∈ Y.powerset, (-1) ^ (Y \ S).card * H (ind S) r) 0 =
      ∑ S ∈ Y.powerset, (-1) ^ (Y \ S).card * deriv (deriv (H (ind S))) 0 := by
    rw [c1.deriv_eq]
    exact (HasDerivAt.fun_sum fun S _ => (hHd S).2.hasDerivAt.const_mul _).deriv
  rw [J_congr hkey, J, c1.eq_of_nhds, c2]
  unfold alt at b0 b1 b2
  rw [hlen] at b0 b1 b2
  have h9 : 6 * θ * Y.card * (2 / ρ) ^ Y.card = 2 * θ * Y.card * (2 / ρ) ^ Y.card +
    2 * θ * Y.card * (2 / ρ) ^ Y.card + 2 * (2 * θ * Y.card) * (2 / ρ) ^ Y.card / 2 := by ring
  rw [h9]
  exact add_le_add (add_le_add b0 b1) (div_le_div_of_nonneg_right b2 (by norm_num))

/-- 连通集的计数，写成钉住求和。 -/
theorem sum_conn_le (hsymm : ∀ x y, T x y → T y x)
    (hdeg : ∀ x ∈ Λ, (Λ.filter (T x)).card ≤ D) {ε : ℝ} (hε : 0 ≤ ε)
    (hD : D * (ε * Real.exp 1) ≤ 1) (x : ι) :
    ∑ Y ∈ (Λ.powerset.filter (Conn T)).filter (fun Y => x ∈ Y), ε ^ Y.card ≤ ε * Real.exp 1 := by
  set s : ι → Finset ι := fun a => {a} with hs
  have hcard : ∀ a : ι, ((s a \ (∅ : Finset ι)).card : ℝ) = 1 := fun a => by simp [hs]
  have hg : ∀ Z : Finset ι, gw (fun _ => (1 : ℝ)) Z = 1 := fun Z => by simp [gw]
  have h1 := sum_gw_nact_le (T := T) (Λ := Λ) (Fz := ∅) (s := s) (S := Λ) hsymm
    (fun a ha => singleton_subset_iff.2 ha) (V := fun _ => True)
    (fun 𝒞 _ _ a _ b _ hne ht => by
      rcases ht with ht | ht
      · exact absurd ht hne
      · simp only [Apart, hs, mem_singleton, not_forall, not_not] at ht
        obtain ⟨u, rfl, v, rfl, ht⟩ := ht
        exact ⟨u, by simp [hs], v, by simp [hs], ht⟩)
    (γ := fun _ => 1) (fun _ => le_rfl) (w := fun _ => ε) (fun _ => hε) (μ := ε * Real.exp 1)
    (D := D) (by positivity) (Nat.cast_nonneg _) (fun y _ => by
      have h2 : Λ.filter (fun a => y ∈ s a) ⊆ {y} := fun a ha => by
        have := (mem_filter.1 ha).2; simp only [hs, mem_singleton] at this ⊢; exact this.symm
      refine (sum_le_sum_of_subset_of_nonneg h2 fun a _ _ => ?_).trans (le_of_eq ?_)
      · rw [hg]; positivity
      · rw [sum_singleton, hg, hcard, one_mul])
    (fun y hy => by rw [Finset.sdiff_empty] at hy ⊢; exact_mod_cast hdeg y hy) hD x
  have h2 : ∑ a ∈ Λ.filter (fun a => x ∈ s a),
      gw (fun _ => (1 : ℝ)) (s a) * ε * Real.exp ((s a \ ∅).card) ≤ ε * Real.exp 1 := by
    have h2 : Λ.filter (fun a => x ∈ s a) ⊆ {x} := fun a ha => by
      have := (mem_filter.1 ha).2; simp only [hs, mem_singleton] at this ⊢; exact this.symm
    refine (sum_le_sum_of_subset_of_nonneg h2 fun a _ _ => ?_).trans (le_of_eq ?_)
    · rw [hg]; positivity
    · rw [sum_singleton, hg, hcard, one_mul]
  refine le_trans ?_ (h1.trans h2)
  have h3 : (Λ.powerset.filter (Conn T)).filter (fun Y => x ∈ Y) ⊆
      Λ.powerset.filter (fun Y => x ∈ Y) := fun Y hY => by
    obtain ⟨h4, h5⟩ := mem_filter.1 hY
    exact mem_filter.2 ⟨(mem_filter.1 h4).1, h5⟩
  have hnn : ∀ Z, 0 ≤ nact T s Λ (fun _ => True) (fun _ => ε) Z := fun Z =>
    nact_nonneg (fun _ => hε) Z
  refine le_trans (sum_le_sum fun Y hY => ?_) (sum_le_sum_of_subset_of_nonneg h3 fun Z _ _ => ?_)
  · obtain ⟨h4, _⟩ := mem_filter.1 hY
    obtain ⟨h5, h6⟩ := mem_filter.1 h4
    rw [hg, one_mul, nact, Extraction.act]
    have h7 : supp s Y = Y := by simp [supp, hs]
    have h8 : Conn (tch T s) Y := by
      refine ⟨h6.1, fun A h1 h2 h3 => h6.2 A h1 h2 fun u hu v hv hv' ht => h3 u hu v hv hv' ?_⟩
      exact Or.inr fun h9 => h9 u (mem_singleton_self _) v (mem_singleton_self _) ht
    have h9 := single_le_sum (f := fun 𝒞 : Finset ι => if True then ∏ _a ∈ 𝒞, ε else 0)
      (s := (Λ.powerset.filter (Conn (tch T s))).filter fun 𝒞 => supp s 𝒞 = Y)
      (fun 𝒞 _ => by simp only [if_true]; exact prod_nonneg fun _ _ => hε)
      (mem_filter.2 ⟨mem_filter.2 ⟨h5, h8⟩, h7⟩)
    simp only [if_true, prod_const] at h9 ⊢
    exact h9
  · rw [hg, one_mul]; exact hnn Z

end

end GasLog

end ConformalPhi4
