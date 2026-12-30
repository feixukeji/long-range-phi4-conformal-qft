/-
引理 14.3 的抽象形式：每一步映射可以不同的流 `u_{k+1} = f_{(k)}(u_k)`。

(a) 打靶法给出临界值的存在；非 `μ` 分量的 Lipschitz 常数允许略大于 1，只要小于 `μ` 方向的增长率，临界值唯一。
(b) 若 `f_{(k)} - f → 0`，而 `f` 满足 `FlowLip`（`κ < 1`），则 `f_{(k)}` 的临界轨道与 `f` 的临界轨道之差趋于零。
-/
import ConformalPhi4.CriticalOrbit

open Filter Topology Set

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace NonAuto

open CriticalOrbit

/-- `u_{k+1} = G_k(u_k)`。 -/
def orb {X : Type*} (G : ℕ → X → X) (u : X) : ℕ → X
  | 0 => u
  | k + 1 => G k (orb G u k)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `|μ| ≤ r`，`v ∈ S`。 -/
def boxS (r : ℝ) (S : Set V) : Set (ℝ × V) := {u | |u.1| ≤ r ∧ u.2 ∈ S}

lemma clamp_memS {r : ℝ} (hr : 0 < r) {S : Set V} {u : ℝ × V} (hu : u.2 ∈ S) : clamp r u ∈ boxS r S :=
  ⟨abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, hu⟩

/-- 存在性的前提；第 `k` 步的 `v` 分量在集合 `S k` 中。 -/
structure Hyp (lam : ℝ) (rho : ℕ → ℝ × V → ℝ) (U : ℕ → ℝ × V → V) (r : ℝ) (S : ℕ → Set V) (δ : ℝ) : Prop where
  r_pos : 0 < r
  lam_pos : 0 < lam
  gap : r + δ < lam * r
  rho_bound : ∀ k, ∀ u ∈ boxS r (S k), |rho k u| ≤ δ
  U_maps : ∀ k, ∀ u ∈ boxS r (S k), U k u ∈ S (k + 1)
  rho_cont : ∀ k, ContinuousOn (rho k) (boxS r (S k))
  U_cont : ∀ k, ContinuousOn (U k) (boxS r (S k))

variable {lam : ℝ} {rho : ℕ → ℝ × V → ℝ} {U : ℕ → ℝ × V → V} {r r' δ : ℝ} {S : ℕ → Set V}

/-- **临界值的存在**（引理 14.3(a)）。 -/
theorem exists_critical (h : Hyp lam rho U r S δ) {v₀ : V} (hv₀ : v₀ ∈ S 0) :
    ∃ μ₀ : ℝ, |μ₀| ≤ r ∧ ∀ k, orb (fun k => step lam (rho k) (U k)) (μ₀, v₀) k ∈ boxS r (S k) := by
  set G : ℕ → ℝ × V → ℝ × V := fun k => cstep lam (rho k) (U k) r with hG
  have hv : ∀ (μ : ℝ) k, (orb G (μ, v₀) k).2 ∈ S k := by
    intro μ k
    induction k with
    | zero => exact hv₀
    | succ k ih => exact h.U_maps k _ (clamp_memS h.r_pos ih)
  have hcont : ∀ k, Continuous fun μ : ℝ => orb G (μ, v₀) k := by
    intro k
    induction k with
    | zero => exact (by fun_prop : Continuous fun μ : ℝ => (μ, v₀))
    | succ k ih =>
      have h1 : Continuous fun μ : ℝ => clamp r (orb G (μ, v₀) k) := (continuous_clamp r).comp ih
      have h2 : ∀ μ, clamp r (orb G (μ, v₀) k) ∈ boxS r (S k) := fun μ => clamp_memS h.r_pos (hv μ k)
      exact ((continuous_const.mul (continuous_fst.comp ih)).add
        ((h.rho_cont k).comp_continuous h1 h2)).prodMk ((h.U_cont k).comp_continuous h1 h2)
  have hup : ∀ μ k, r ≤ (orb G (μ, v₀) k).1 → r < (orb G (μ, v₀) (k + 1)).1 := by
    intro μ k hk
    have h1 := (abs_le.1 (h.rho_bound k _ (clamp_memS h.r_pos (hv μ k)))).1
    have h2 := mul_le_mul_of_nonneg_left hk h.lam_pos.le
    have h3 := h.gap
    show r < lam * (orb G (μ, v₀) k).1 + rho k (clamp r (orb G (μ, v₀) k))
    linarith
  have hdn : ∀ μ k, (orb G (μ, v₀) k).1 ≤ -r → (orb G (μ, v₀) (k + 1)).1 < -r := by
    intro μ k hk
    have h1 := (abs_le.1 (h.rho_bound k _ (clamp_memS h.r_pos (hv μ k)))).2
    have h2 := mul_le_mul_of_nonneg_left hk h.lam_pos.le
    have h3 := h.gap
    show lam * (orb G (μ, v₀) k).1 + rho k (clamp r (orb G (μ, v₀) k)) < -r
    linarith
  have hup' : ∀ μ k n, r < (orb G (μ, v₀) k).1 → r < (orb G (μ, v₀) (k + n)).1 := by
    intro μ k n hk
    induction n with
    | zero => exact hk
    | succ n ih => exact hup μ (k + n) ih.le
  have hdn' : ∀ μ k n, (orb G (μ, v₀) k).1 < -r → (orb G (μ, v₀) (k + n)).1 < -r := by
    intro μ k n hk
    induction n with
    | zero => exact hk
    | succ n ih => exact hdn μ (k + n) ih.le
  set Op : Set ℝ := ⋃ k, {μ | r < (orb G (μ, v₀) k).1} with hOp
  set Om : Set ℝ := ⋃ k, {μ | (orb G (μ, v₀) k).1 < -r} with hOm
  have hOpo : IsOpen Op := isOpen_iUnion fun k => isOpen_lt continuous_const (continuous_fst.comp (hcont k))
  have hOmo : IsOpen Om := isOpen_iUnion fun k => isOpen_lt (continuous_fst.comp (hcont k)) continuous_const
  have hex : ∃ μ ∈ Icc (-r) r, μ ∉ Op ∧ μ ∉ Om := by
    by_contra hno
    push Not at hno
    have hcov : Icc (-r) r ⊆ Op ∪ Om := fun μ hμ => by
      by_cases h1 : μ ∈ Op
      · exact Or.inl h1
      · exact Or.inr (hno μ hμ h1)
    have hne1 : (Icc (-r) r ∩ Op).Nonempty :=
      ⟨r, ⟨by linarith [h.r_pos], le_rfl⟩, mem_iUnion.2 ⟨1, hup r 0 le_rfl⟩⟩
    have hne2 : (Icc (-r) r ∩ Om).Nonempty :=
      ⟨-r, ⟨le_rfl, by linarith [h.r_pos]⟩, mem_iUnion.2 ⟨1, hdn (-r) 0 le_rfl⟩⟩
    obtain ⟨μ, -, h1, h2⟩ := isPreconnected_Icc Op Om hOpo hOmo hcov hne1 hne2
    obtain ⟨k, hk⟩ := mem_iUnion.1 h1
    obtain ⟨n, hn⟩ := mem_iUnion.1 h2
    have h3 := hup' μ k n hk
    have h4 := hdn' μ n k hn
    rw [add_comm n k] at h4
    linarith [h.r_pos]
  obtain ⟨μ₀, hμ₀, h1, h2⟩ := hex
  have hbd : ∀ k, |(orb G (μ₀, v₀) k).1| ≤ r := fun k => abs_le.2
    ⟨not_lt.1 fun h3 => h2 (mem_iUnion.2 ⟨k, h3⟩), not_lt.1 fun h3 => h1 (mem_iUnion.2 ⟨k, h3⟩)⟩
  have heq : ∀ k, orb (fun k => step lam (rho k) (U k)) (μ₀, v₀) k = orb G (μ₀, v₀) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [orb, orb, ih, hG]
      simp only [cstep]
      rw [← hG, clamp_eq (hbd k), step]
  exact ⟨μ₀, abs_le.2 hμ₀, fun k => by rw [heq]; exact ⟨hbd k, hv μ₀ k⟩⟩

/-- 唯一性的前提：非 `μ` 分量的 Lipschitz 常数 `≤ ρ`，`ρ > 1`。 -/
structure Lip (lam : ℝ) (rho : ℕ → ℝ × V → ℝ) (U : ℕ → ℝ × V → V) (r r' η ρ : ℝ) : Prop where
  ρ_gt : 1 < ρ
  gap : ρ + η ≤ lam
  U_lip : ∀ k, ∀ u ∈ box V r r', ∀ u' ∈ box V r r', ‖U k u - U k u'‖ ≤ ρ * ‖u - u'‖
  rho_lip : ∀ k, ∀ u ∈ box V r r', ∀ u' ∈ box V r r', |rho k u - rho k u'| ≤ η * ‖u - u'‖

/-- 两条留在盒中的轨道，`μ` 分量之差不超过其余分量之差。 -/
theorem out_cone {η ρ : ℝ} (h : Lip lam rho U r r' η ρ) {u u' : ℝ × V}
    (hu : ∀ k, orb (fun k => step lam (rho k) (U k)) u k ∈ box V r r')
    (hu' : ∀ k, orb (fun k => step lam (rho k) (U k)) u' k ∈ box V r r') (k : ℕ) :
    |(orb (fun k => step lam (rho k) (U k)) u k).1 - (orb (fun k => step lam (rho k) (U k)) u' k).1| ≤
      ‖(orb (fun k => step lam (rho k) (U k)) u k).2 - (orb (fun k => step lam (rho k) (U k)) u' k).2‖ := by
  set a := orb (fun k => step lam (rho k) (U k)) u with ha
  set a' := orb (fun k => step lam (rho k) (U k)) u' with ha'
  have hU : ∀ k, ‖(a (k + 1)).2 - (a' (k + 1)).2‖ ≤ ρ * ‖a k - a' k‖ := fun k => h.U_lip k _ (hu k) _ (hu' k)
  have hcone : ∀ k, ‖(a k).2 - (a' k).2‖ ≤ |(a k).1 - (a' k).1| →
      ρ * |(a k).1 - (a' k).1| ≤ |(a (k + 1)).1 - (a' (k + 1)).1| := by
    intro k hk
    have hn : ‖a k - a' k‖ = |(a k).1 - (a' k).1| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]; exact max_eq_left hk
    have h1 := h.rho_lip k _ (hu k) _ (hu' k)
    rw [hn] at h1
    have h2 : (a (k + 1)).1 - (a' (k + 1)).1 = lam * ((a k).1 - (a' k).1) + (rho k (a k) - rho k (a' k)) := by
      show lam * (a k).1 + rho k (a k) - (lam * (a' k).1 + rho k (a' k)) = _
      ring
    have h3 : |lam * ((a k).1 - (a' k).1)| ≤ |(a (k + 1)).1 - (a' (k + 1)).1| + |rho k (a k) - rho k (a' k)| := by
      have : lam * ((a k).1 - (a' k).1) = ((a (k + 1)).1 - (a' (k + 1)).1) - (rho k (a k) - rho k (a' k)) := by
        rw [h2]; ring
      rw [this]; exact abs_sub _ _
    have h4 : (ρ + η) * |(a k).1 - (a' k).1| ≤ |lam * ((a k).1 - (a' k).1)| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h.gap.trans (le_abs_self _)) (abs_nonneg _)
    linarith
  by_contra hlt
  push Not at hlt
  have hpos : 0 < |(a k).1 - (a' k).1| := (norm_nonneg _).trans_lt hlt
  have hgrow : ∀ n, ρ ^ n * |(a k).1 - (a' k).1| ≤ |(a (k + n)).1 - (a' (k + n)).1| ∧
      ‖(a (k + n)).2 - (a' (k + n)).2‖ ≤ |(a (k + n)).1 - (a' (k + n)).1| := by
    intro n
    induction n with
    | zero => exact ⟨by simp, hlt.le⟩
    | succ n ih =>
      have h1 := hcone _ ih.2
      have hρ := h.ρ_gt
      refine ⟨?_, ?_⟩
      · calc ρ ^ (n + 1) * |(a k).1 - (a' k).1| = ρ * (ρ ^ n * |(a k).1 - (a' k).1|) := by ring
          _ ≤ ρ * |(a (k + n)).1 - (a' (k + n)).1| := mul_le_mul_of_nonneg_left ih.1 (by linarith)
          _ ≤ _ := h1
      · have hn : ‖a (k + n) - a' (k + n)‖ = |(a (k + n)).1 - (a' (k + n)).1| := by
          rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]; exact max_eq_left ih.2
        have h2 := hU (k + n)
        rw [hn] at h2
        exact h2.trans h1
  have hbdd : ∀ n, ρ ^ n * |(a k).1 - (a' k).1| ≤ 2 * r := by
    intro n
    refine (hgrow n).1.trans ((abs_sub _ _).trans ?_)
    have h1 : |(a (k + n)).1| ≤ r := (hu (k + n)).1
    have h2 : |(a' (k + n)).1| ≤ r := (hu' (k + n)).1
    linarith
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h.ρ_gt).atTop_mul_const
    hpos).eventually_gt_atTop (2 * r) |>.exists
  exact absurd (hbdd n) (not_le.2 hn)

/-- **临界值唯一**（引理 14.3(a)）。 -/
theorem critical_unique {η ρ : ℝ} (h : Lip lam rho U r r' η ρ) {v₀ : V} {μ₀ μ₀' : ℝ}
    (hu : ∀ k, orb (fun k => step lam (rho k) (U k)) (μ₀, v₀) k ∈ box V r r')
    (hu' : ∀ k, orb (fun k => step lam (rho k) (U k)) (μ₀', v₀) k ∈ box V r r') : μ₀ = μ₀' := by
  have := out_cone h hu hu' 0
  simp only [orb, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- `s_{K+1} ≤ θ s_K + e_K` 的上确界论证：有界序列 `m` 满足后面的不等式则趋于零。 -/
lemma tendsto_zero_of_sup {m e : ℕ → ℝ} {θ B : ℝ} (hm0 : ∀ k, 0 ≤ m k) (hmB : ∀ k, m k ≤ B) (hθ : θ < 1)
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ K s ē, (∀ k ≥ K, m k ≤ s) → (∀ k ≥ K, e k ≤ ē) → ∀ k ≥ K + 1, m k ≤ θ * s + ē) :
    Tendsto m atTop (𝓝 0) := by
  set s : ℕ → ℝ := fun K => ⨆ k, m (K + k) with hs
  have hbd : ∀ K, BddAbove (range fun k => m (K + k)) := fun K => ⟨B, by rintro _ ⟨k, rfl⟩; exact hmB _⟩
  have hle : ∀ K, ∀ k ≥ K, m k ≤ s K := fun K k hk => by
    have := le_ciSup (hbd K) (k - K)
    rwa [Nat.add_sub_cancel' hk] at this
  have hs0 : ∀ K, 0 ≤ s K := fun K => (hm0 _).trans (hle K K le_rfl)
  have hanti : Antitone s := antitone_nat_of_succ_le fun K => ciSup_le fun k => hle K _ (by omega)
  have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨K, rfl⟩; exact hs0 K⟩
  set l := ⨅ K, s K with hl
  have hl0 : 0 ≤ l := le_ciInf hs0
  have hl1 : l ≤ θ * l := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h1 : ∀ᶠ K in atTop, ∀ k ≥ K, e k ≤ η := by
      obtain ⟨K₀, hK₀⟩ := (eventually_atTop.1 (he.eventually_le_const hη))
      exact eventually_atTop.2 ⟨K₀, fun K hK k hk => hK₀ k (hK.trans hk)⟩
    refine le_of_tendsto_of_tendsto (hlim.comp (tendsto_add_atTop_nat 1)) ((hlim.const_mul θ).add_const η) ?_
    filter_upwards [h1] with K hK
    exact ciSup_le fun k => h K (s K) η (hle K) hK _ (by change _ ≥ _; simp only [ge_iff_le]; omega)
  have hl2 : l = 0 := le_antisymm (by nlinarith) hl0
  rw [hl2] at hlim
  exact squeeze_zero hm0 (fun k => hle k k le_rfl) hlim

/-- **引理 14.3(b)** 的抽象形式：`a` 是 `f` 的轨道，`b` 是近似轨道，误差 `e_k → 0`，都留在盒中，则 `a_k - b_k → 0`。 -/
theorem tendsto_critical {ρh : ℝ × V → ℝ} {Uh : ℝ × V → V} {κ η ρ : ℝ} (h : FlowLip lam ρh Uh r r' κ η ρ)
    (hκ : κ < 1) (hη : 0 ≤ η) {a b : ℕ → ℝ × V} {e : ℕ → ℝ} (ha : ∀ k, a k ∈ box V r r') (hb : ∀ k, b k ∈ box V r r')
    (hae : ∀ k, a (k + 1) = step lam ρh Uh (a k)) (hbe : ∀ k, ‖b (k + 1) - step lam ρh Uh (b k)‖ ≤ e k)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto (fun k => ‖b k - a k‖) atTop (𝓝 0) := by
  have hlam : 1 + η < lam := by have := h.gap; have := h.ρ_gt; linarith
  have hlam0 : 0 < lam := by linarith
  have hb0 : ∀ k, ‖b k - a k‖ ≤ 2 * max r r' := fun k => by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖b k‖ ≤ max r r' := by
      rw [Prod.norm_def]; exact max_le ((hb k).1.trans (le_max_left _ _)) ((hb k).2.trans (le_max_right _ _))
    have h2 : ‖a k‖ ≤ max r r' := by
      rw [Prod.norm_def]; exact max_le ((ha k).1.trans (le_max_left _ _)) ((ha k).2.trans (le_max_right _ _))
    linarith
  refine tendsto_zero_of_sup (θ := max κ ((1 + η) / lam)) (fun k => norm_nonneg _) hb0
    (max_lt hκ ((div_lt_one hlam0).2 hlam)) he ?_
  intro K s ē hs hē k hk
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs K le_rfl)
  have hē0 : 0 ≤ ē := ((norm_nonneg _).trans (hbe K)).trans (hē K le_rfl)
  have hd : ∀ k, b (k + 1) - a (k + 1) = (b (k + 1) - step lam ρh Uh (b k)) +
      (step lam ρh Uh (b k) - step lam ρh Uh (a k)) := fun k => by rw [hae]; abel
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · -- `μ` 分量：从下一步反解
    have h1 := hbe k
    have h2 := (norm_fst_le _).trans h1
    have h3 : (b (k + 1) - a (k + 1)).1 = (b (k + 1) - step lam ρh Uh (b k)).1 +
        (lam * (b k - a k).1 + (ρh (b k) - ρh (a k))) := by
      rw [hd]
      simp only [Prod.fst_add, step, Prod.fst_sub]; ring
    have h4 := (norm_fst_le (b (k + 1) - a (k + 1))).trans (hs (k + 1) (by omega))
    have h5 := (h.rho_lip _ (hb k) _ (ha k)).trans (mul_le_mul_of_nonneg_left (hs k (by omega)) hη)
    have h6 := h2.trans (hē k (by omega))
    have h7 : lam * |(b k - a k).1| ≤ s + η * s + ē := by
      have h8 : lam * (b k - a k).1 = (b (k + 1) - a (k + 1)).1 - (b (k + 1) - step lam ρh Uh (b k)).1 -
          (ρh (b k) - ρh (a k)) := by rw [h3]; ring
      have h8' : lam * |(b k - a k).1| = |lam * (b k - a k).1| := by rw [abs_mul, abs_of_pos hlam0]
      rw [h8', h8]
      refine (abs_sub _ _).trans ?_
      have h9 := abs_sub (b (k + 1) - a (k + 1)).1 (b (k + 1) - step lam ρh Uh (b k)).1
      rw [Real.norm_eq_abs] at h4 h6
      linarith
    rw [Real.norm_eq_abs]
    have h10 : |(b k - a k).1| ≤ (1 + η) / lam * s + ē := by
      have h11 : |(b k - a k).1| ≤ (s + η * s + ē) / lam := by rw [le_div_iff₀ hlam0]; linarith
      refine h11.trans ?_
      have h12 : ē / lam ≤ ē := div_le_self hē0 (by linarith)
      have h13 : (s + η * s + ē) / lam = (1 + η) / lam * s + ē / lam := by ring
      linarith
    exact h10.trans (by have := mul_le_mul_of_nonneg_right (le_max_right κ ((1 + η) / lam)) hs0; linarith)
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := ((norm_snd_le _).trans (hbe j)).trans (hē j (by omega))
    have h2 := (h.U_lip _ (hb j) _ (ha j)).trans (mul_le_mul_of_nonneg_left (hs j (by omega)) h.κ_nonneg)
    rw [hd, Prod.snd_add]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖(step lam ρh Uh (b j) - step lam ρh Uh (a j)).2‖ ≤ κ * s := h2
    have := mul_le_mul_of_nonneg_right (le_max_left κ ((1 + η) / lam)) hs0
    linarith

end NonAuto

end ConformalPhi4
