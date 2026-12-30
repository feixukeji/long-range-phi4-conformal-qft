/-
引理 9.1(b)：连通族之和的界。

设权 `w ≥ 0`、大小 `n`、对称关系 `r` 满足 `∑_{E' ~ E} w(E') e^{n(E')} ≤ τ n(E)`，`0 ≤ τ ≤ 1`。则对固定的 `X`，
`∑ ∏_{E ∈ 𝒞} w(E) ≤ e^{τ n(X)}`，求和取遍使 `{X} ∪ 𝒞` 连通的有限集 `𝒞`。

证明不用生成树：把 `𝒞` 分成连通分支，每个分支与 `X` 接触，对 `S` 的元素个数归纳。
-/
import ConformalPhi4.Cluster
import Mathlib.Analysis.Complex.Exponential

open Finset

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Cluster

open Classical in
section

variable {α : Type*} [DecidableEq α] {r : α → α → Prop}

lemma sum_le_of_injOn {β γ : Type*} {s : Finset β} {t : Finset γ} {f : β → ℝ} {g : γ → ℝ}
    (e : β → γ) (hg : ∀ y ∈ t, 0 ≤ g y) (he : ∀ x ∈ s, e x ∈ t)
    (hinj : ∀ x ∈ s, ∀ x' ∈ s, e x = e x' → x = x') (hfg : ∀ x ∈ s, f x ≤ g (e x)) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  calc ∑ x ∈ s, f x ≤ ∑ x ∈ s, g (e x) := sum_le_sum hfg
    _ = ∑ y ∈ s.image e, g y := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 he) fun y hy _ => hg y hy

/-- 使 `{X} ∪ 𝒞` 连通的 `𝒞 ⊆ S` 的权之和。 -/
noncomputable def pinned (r : α → α → Prop) (w : α → ℝ) (S : Finset α) (X : α) : ℝ :=
  ∑ 𝒞 ∈ S.powerset.filter (fun 𝒞 => Conn r (insert X 𝒞)), ∏ E ∈ 𝒞, w E

/-- `{X} ∪ 𝒞` 连通时，`𝒞` 的每个连通分支都与 `X` 接触。 -/
lemma exists_touch (hs : ∀ x y, r x y → r y x) {𝒞 : Finset α} {X : α} (hX : X ∉ 𝒞)
    (hc : Conn r (insert X 𝒞)) {a : α} (ha : a ∈ 𝒞) : ∃ b ∈ comp r 𝒞 a, r X b := by
  by_contra hno
  push Not at hno
  have hsub : comp r 𝒞 a ⊆ insert X 𝒞 := (comp_subset _ _).trans (subset_insert _ _)
  have hcl : Closed r (insert X 𝒞) (comp r 𝒞 a) := by
    intro x hx y hy hyn hxy
    rcases mem_insert.1 hy with rfl | hy
    · exact hno x hx (hs _ _ hxy)
    · exact closed_comp 𝒞 a x hx y hy hyn hxy
  have h := hc.2 _ hsub ⟨a, mem_comp_self ha⟩ hcl
  have : X ∈ comp r 𝒞 a := h ▸ mem_insert_self _ _
  exact hX (comp_subset _ _ this)

/-- **引理 9.1(b)**（`X ∉ S`；`S` 任意有限）。 -/
theorem pinned_le (hs : ∀ x y, r x y → r y x) {w n : α → ℝ} (hw : ∀ E, 0 ≤ w E)
    (hn : ∀ E, 0 ≤ n E) {τ : ℝ} (hτ1 : τ ≤ 1) (S : Finset α)
    (hsum : ∀ E, ∑ E' ∈ S.filter (r E), w E' * Real.exp (n E') ≤ τ * n E) (X : α) (hX : X ∉ S) :
    pinned r w S X ≤ Real.exp (τ * n X) := by
  induction hk : S.card using Nat.strong_induction_on generalizing S X with
  | _ k ih =>
    subst hk
    set Φ : Finset α → ℝ := fun 𝒜 => ∏ E ∈ 𝒜, w E with hΦ
    have hΦ0 : ∀ 𝒜, 0 ≤ Φ 𝒜 := fun 𝒜 => prod_nonneg fun E _ => hw E
    set Q := (S.powerset.filter (Conn r)).filter (fun 𝒜 => ∃ b ∈ 𝒜, r X b) with hQ
    -- 第一步：分成与 `X` 接触的连通分支
    have h1 : pinned r w S X ≤ ∑ 𝒦 ∈ Q.powerset, ∏ 𝒜 ∈ 𝒦, Φ 𝒜 := by
      rw [pinned]
      refine sum_le_of_injOn (fun 𝒞 => 𝒞.image (comp r 𝒞)) ?_ ?_ ?_ ?_
      · intro 𝒦 _; exact prod_nonneg fun 𝒜 _ => hΦ0 𝒜
      · intro 𝒞 h𝒞
        obtain ⟨h2, h3⟩ := mem_filter.1 h𝒞
        have hCS := mem_powerset.1 h2
        refine mem_powerset.2 fun 𝒜 h𝒜 => ?_
        obtain ⟨a, ha, rfl⟩ := mem_image.1 h𝒜
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 ((comp_subset _ _).trans hCS),
          conn_comp hs ha⟩, exists_touch hs (fun h => hX (hCS h)) h3 ha⟩
      · have hU : ∀ 𝒞 : Finset α, (𝒞.image (comp r 𝒞)).biUnion id = 𝒞 := by
          intro 𝒞; ext x
          simp only [mem_biUnion, mem_image, id]
          constructor
          · rintro ⟨_, ⟨a, _, rfl⟩, hx⟩; exact comp_subset _ _ hx
          · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, mem_comp_self hx⟩
        intro 𝒞 _ 𝒞' _ he
        have := congrArg (fun 𝒦 : Finset (Finset α) => 𝒦.biUnion id) he
        simpa only [hU] using this
      · intro 𝒞 _
        have hdis : ∀ 𝒜 ∈ 𝒞.image (comp r 𝒞), ∀ ℬ ∈ 𝒞.image (comp r 𝒞), 𝒜 ≠ ℬ →
            Disjoint 𝒜 ℬ := by
          intro 𝒜 h𝒜 ℬ hℬ hne
          obtain ⟨a, ha, rfl⟩ := mem_image.1 h𝒜
          obtain ⟨b, hb, rfl⟩ := mem_image.1 hℬ
          rw [disjoint_left]
          intro x hx hx'
          apply hne
          have key : ∀ c, c ∈ 𝒞 → x ∈ comp r 𝒞 c → comp r 𝒞 x = comp r 𝒞 c := by
            intro c hc hxc
            have h5 : comp r 𝒞 x ⊆ comp r 𝒞 c := comp_min (comp_subset _ _) hxc (closed_comp _ _)
            refine (conn_comp hs hc).2 _ h5 ⟨x, mem_comp_self (comp_subset _ _ hxc)⟩ ?_
            exact fun u hu v hv hvn => closed_comp 𝒞 x u hu v (comp_subset _ _ hv) hvn
          rw [← key a ha hx, ← key b hb hx']
        show ∏ E ∈ 𝒞, w E ≤ ∏ 𝒜 ∈ 𝒞.image (comp r 𝒞), ∏ E ∈ 𝒜, w E
        rw [← prod_biUnion hdis]
        refine le_of_eq (prod_congr ?_ fun _ _ => rfl)
        ext x
        simp only [mem_biUnion, mem_image, id]
        constructor
        · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, mem_comp_self hx⟩
        · rintro ⟨_, ⟨a, _, rfl⟩, hx⟩; exact comp_subset _ _ hx
    -- 第二步：`∑_{𝒦 ⊆ Q} ∏ = ∏ (1 + Φ) ≤ exp ∑ Φ`
    have h2 : ∑ 𝒦 ∈ Q.powerset, ∏ 𝒜 ∈ 𝒦, Φ 𝒜 ≤ Real.exp (∑ 𝒜 ∈ Q, Φ 𝒜) := by
      rw [← prod_one_add, Real.exp_sum]
      refine prod_le_prod (fun 𝒜 _ => by linarith [hΦ0 𝒜]) fun 𝒜 _ => ?_
      linarith [Real.add_one_le_exp (Φ 𝒜)]
    -- 第三步：每个 `𝒜 ∈ Q` 含一个与 `X` 接触的 `E'`
    have h3 : ∑ 𝒜 ∈ Q, Φ 𝒜 ≤ ∑ E' ∈ S.filter (r X), w E' * pinned r w (S.erase E') E' := by
      have h4 : ∀ E' ∈ S.filter (r X), w E' * pinned r w (S.erase E') E' =
          ∑ 𝒜 ∈ (S.powerset.filter (Conn r)).filter (fun 𝒜 => E' ∈ 𝒜), Φ 𝒜 := by
        intro E' hE'
        have hE'S := (mem_filter.1 hE').1
        rw [pinned, mul_sum]
        refine sum_nbij' (fun 𝒞 => insert E' 𝒞) (fun 𝒜 => 𝒜.erase E') ?_ ?_ ?_ ?_ ?_
        · intro 𝒞 h𝒞
          obtain ⟨h5, h6⟩ := mem_filter.1 h𝒞
          refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 ?_, h6⟩, mem_insert_self _ _⟩
          exact insert_subset hE'S ((mem_powerset.1 h5).trans (erase_subset _ _))
        · intro 𝒜 h𝒜
          obtain ⟨h5, h6⟩ := mem_filter.1 h𝒜
          obtain ⟨h7, h8⟩ := mem_filter.1 h5
          refine mem_filter.2 ⟨mem_powerset.2 (erase_subset_erase _ (mem_powerset.1 h7)), ?_⟩
          rwa [insert_erase h6]
        · intro 𝒞 h𝒞
          have h5 := mem_powerset.1 (mem_filter.1 h𝒞).1
          exact erase_insert fun h => (mem_erase.1 (h5 h)).1 rfl
        · intro 𝒜 h𝒜
          exact insert_erase (mem_filter.1 h𝒜).2
        · intro 𝒞 h𝒞
          have h5 := mem_powerset.1 (mem_filter.1 h𝒞).1
          exact (prod_insert fun h => (mem_erase.1 (h5 h)).1 rfl).symm
      rw [sum_congr rfl h4]
      calc ∑ 𝒜 ∈ Q, Φ 𝒜 ≤ ∑ 𝒜 ∈ Q, ∑ E' ∈ (S.filter (r X)).filter (fun E' => E' ∈ 𝒜), Φ 𝒜 := by
            refine sum_le_sum fun 𝒜 h𝒜 => ?_
            obtain ⟨h5, b, hb, hrb⟩ := mem_filter.1 h𝒜
            have hbS := mem_powerset.1 (mem_filter.1 h5).1 hb
            exact single_le_sum (f := fun _ => Φ 𝒜) (fun _ _ => hΦ0 𝒜)
              (mem_filter.2 ⟨mem_filter.2 ⟨hbS, hrb⟩, hb⟩)
        _ ≤ ∑ 𝒜 ∈ S.powerset.filter (Conn r),
              ∑ E' ∈ (S.filter (r X)).filter (fun E' => E' ∈ 𝒜), Φ 𝒜 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun 𝒜 _ _ =>
              sum_nonneg fun _ _ => hΦ0 𝒜
        _ = _ := by
            refine sum_comm' fun 𝒜 E' => ?_
            simp only [mem_filter]
            tauto
    -- 第四步：归纳假设
    have h5 : ∑ E' ∈ S.filter (r X), w E' * pinned r w (S.erase E') E' ≤ τ * n X := by
      refine le_trans (sum_le_sum fun E' hE' => ?_) (hsum X)
      have hE'S := (mem_filter.1 hE').1
      refine mul_le_mul_of_nonneg_left ?_ (hw E')
      have h6 := ih (S.erase E').card (card_erase_lt_of_mem hE'S) (S.erase E') (fun E =>
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _)) fun E'' _ _ =>
          mul_nonneg (hw _) (Real.exp_pos _).le).trans (hsum E)) E' (notMem_erase _ _) rfl
      refine h6.trans (Real.exp_le_exp.2 ?_)
      nlinarith [hn E']
    exact h1.trans (h2.trans (Real.exp_le_exp.2 (h3.trans h5)))

/-- 非负权的乘积展开中，对 `t` 的一次项不超过整体。 -/
lemma linear_le_prod {w v : α → ℝ} (hw : ∀ E, 0 ≤ w E) (hv : ∀ E, 0 ≤ v E) {t : ℝ} (ht : 0 ≤ t)
    (𝒞 : Finset α) : (∏ E ∈ 𝒞, w E) + t * ∑ E ∈ 𝒞, v E * ∏ E' ∈ 𝒞.erase E, w E' ≤
      ∏ E ∈ 𝒞, (w E + t * v E) := by
  induction 𝒞 using Finset.induction_on with
  | empty => simp
  | insert c 𝒞 hc ih =>
    rw [prod_insert hc, prod_insert hc, sum_insert hc, erase_insert hc]
    have h1 : ∑ E ∈ 𝒞, v E * ∏ E' ∈ (insert c 𝒞).erase E, w E' =
        w c * ∑ E ∈ 𝒞, v E * ∏ E' ∈ 𝒞.erase E, w E' := by
      rw [mul_sum]
      refine sum_congr rfl fun E hE => ?_
      have hcE : c ≠ E := fun h => hc (h ▸ hE)
      rw [erase_insert_of_ne hcE, prod_insert fun h => hc (mem_of_mem_erase h)]
      ring
    rw [h1]
    have h2 : 0 ≤ ∏ E ∈ 𝒞, w E := prod_nonneg fun E _ => hw E
    have h3 : 0 ≤ ∑ E ∈ 𝒞, v E * ∏ E' ∈ 𝒞.erase E, w E' :=
      sum_nonneg fun E _ => mul_nonneg (hv E) (prod_nonneg fun E' _ => hw E')
    have h4 := mul_le_mul_of_nonneg_left ih (add_nonneg (hw c) (mul_nonneg ht (hv c)))
    nlinarith [mul_nonneg (mul_nonneg ht (hv c)) (mul_nonneg ht h3)]

/-- 引理 9.5(a) 用到的“钉住第二个插入”的树求和：`𝒞` 中恰有一个元素带权 `v`，其余带权 `w`。
若 `w + t v`（`t > 0`）满足引理 9.1(b) 的条件，则和 `≤ t⁻¹ e^{τ n(X)}`。 -/
theorem pinned_linear_le (hs : ∀ x y, r x y → r y x) {w v n : α → ℝ} (hw : ∀ E, 0 ≤ w E)
    (hv : ∀ E, 0 ≤ v E) (hn : ∀ E, 0 ≤ n E) {τ t : ℝ} (hτ1 : τ ≤ 1) (ht : 0 < t) (S : Finset α)
    (hsum : ∀ E, ∑ E' ∈ S.filter (r E), (w E' + t * v E') * Real.exp (n E') ≤ τ * n E) (X : α)
    (hX : X ∉ S) :
    ∑ 𝒞 ∈ S.powerset.filter (fun 𝒞 => Conn r (insert X 𝒞)),
      ∑ E ∈ 𝒞, v E * ∏ E' ∈ 𝒞.erase E, w E' ≤ t⁻¹ * Real.exp (τ * n X) := by
  have h := pinned_le hs (fun E => add_nonneg (hw E) (mul_nonneg ht.le (hv E))) hn hτ1 S hsum X hX
  rw [← div_eq_inv_mul, le_div_iff₀ ht, sum_mul]
  refine le_trans (sum_le_sum fun 𝒞 _ => ?_) h
  have h1 := linear_le_prod hw hv ht.le 𝒞
  have h2 : 0 ≤ ∏ E ∈ 𝒞, w E := prod_nonneg fun E _ => hw E
  linarith

end

end Cluster

end ConformalPhi4
