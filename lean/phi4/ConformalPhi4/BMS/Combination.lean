import ConformalPhi4.BMS.Defect

/-! 将辅助路径的两次消去与尺度收缩合并。对固定的 L，线性项
也有不带收缩因子的较粗界，供四阶余项的圆盘使用。 -/

open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {h t κ d r B C η K : ℝ}
    {F H : ℂ → RemainderData σ hσ} {Q J T : RemainderData σ hσ}

def totalCost (r B C K : ℝ) :=
  K + errorPrice 2 r B C + errorPrice 3 r (B+B) K

lemma totalCost_pos (hr : 0 < r) (hb : 0 ≤ B) (hc : 0 ≤ C) (hk : 0 < K) :
    0 < totalCost r B C K :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hk (errorPrice_nn _ hr hb hc))
    (errorPrice_nn _ hr (add_nonneg hb hb) hk.le)

private lemma delta_estimate (star : Bool) {a b s : ℝ≥0∞}
    (hf : Smooth n L (F 1)) (hg : Smooth n L (H 1))
    (hq : Smooth n L Q) (hj : Smooth n L J) (ht : Smooth n L T)
    (hs : normAt star n L h κ J ≤ s)
    (h₀ : normAt star n L h κ (H 1 - Q) ≤ a)
    (h₁ : normAt star n L h κ (F 1 - H 1 - J) ≤ b)
    (h₂ : normAt star n L h κ (Q - T) ≤ ENNReal.ofReal C) :
    normAt star n L h κ (F 1 - T) ≤ s + (ENNReal.ofReal C + a + b) := by
  have he : F 1 - T = J + ((Q-T + (H 1-Q)) + (F 1-H 1-J)) := by abel
  rw [he]
  refine (normAt_add star hj (((hq.sub ht).add (hg.sub hq)).add ((hf.sub hg).sub hj))).trans
    (add_le_add hs ?_)
  exact (normAt_add star ((hq.sub ht).add (hg.sub hq)) ((hf.sub hg).sub hj)).trans
    (add_le_add ((normAt_add star (hq.sub ht) (hg.sub hq)).trans (add_le_add h₂ h₀)) h₁)

private lemma combine {a b e : ℝ} {s x : ℝ≥0∞} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < C) (hd : 0 < d)
    (hx : x ≤ s + (ENNReal.ofReal (C*d^e) + ENNReal.ofReal (a*d^e) + ENNReal.ofReal (b*d^e))) :
    x ≤ s + ENNReal.ofReal ((C+a+b)*d^e) := by
  rw [add_mul, add_mul,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hx

theorem combine_defects (hs : 4 ≤ σ) (hl : 1 ≤ L) (hh : 0 < h) (ht : 0 < t)
    (hr : 0 < r) (hd : d ∈ Set.Ioc (0:ℝ) 1) (hrd : 1 < radius r d (3/16))
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hk : 0 < K)
    (hf : ∀ X, IsPoly L 1 X → EntireJet n (fun z => F z X))
    (hg : ∀ X, IsPoly L 1 X → EntireJet n (fun z => H z X))
    (hq : Smooth n L Q) (hj : Smooth n L J) (hT : Smooth n L T)
    (hv : ∀ X, IsPoly L 1 X → ∀ φ, Vanish 2 (fun z => H z X φ - z^2 * Q X φ))
    (hv' : ∀ X, IsPoly L 1 X → ∀ φ,
      Vanish 3 (fun z => F z X φ - H z X φ - z^3 * J X φ))
    (hu : ∀ z : ℂ,
      (‖z‖ ≤ radius r d (1/4) → globalFieldNorm n L 1 0 h κ (H z) ≤ ENNReal.ofReal B) ∧
      (‖z‖ ≤ radius r d (11/12) → globalZeroNorm n L 1 0 t (H z) ≤ ENNReal.ofReal B) ∧
      (‖z‖ ≤ radius r d (3/16) → globalFieldNorm n L 1 0 h κ (F z) ≤ ENNReal.ofReal B) ∧
      (‖z‖ ≤ radius r d (11/16) → globalZeroNorm n L 1 0 t (F z) ≤ ENNReal.ofReal B))
    (hq₁ : globalFieldNorm n L 1 0 h κ Q ≤ ENNReal.ofReal (C*d^(1/2:ℝ)))
    (hq₂ : globalZeroNorm n L 1 0 t Q ≤ ENNReal.ofReal (C*d^(2:ℝ)))
    (hj₁ : globalFieldNorm n L 1 0 h κ J ≤ ENNReal.ofReal (K*d^(9/16:ℝ)))
    (hj₂ : globalZeroNorm n L 1 0 t J ≤ ENNReal.ofReal (K*d^(33/16:ℝ)))
    (ht₁ : globalFieldNorm n L 1 0 h κ (Q-T) ≤ ENNReal.ofReal (K*d^(3/4:ℝ)))
    (ht₂ : globalZeroNorm n L 1 0 t (Q-T) ≤ ENNReal.ofReal (K*d^(11/4:ℝ))) :
    globalFieldNorm n L 1 0 h κ (F 1-T) ≤ globalFieldNorm n L 1 0 h κ J +
        ENNReal.ofReal (totalCost r B C K*d^(3/4:ℝ)) ∧
    globalZeroNorm n L 1 0 t (F 1-T) ≤ globalZeroNorm n L 1 0 t J +
        ENNReal.ofReal (totalCost r B C K*d^(11/4:ℝ)) := by
  have h₀ := truncate (F := H) (Q := Q) (m := 2) hs hl hh ht hr hd hb hc hg hq hv
    (a := 1/4) (b := 11/12) (x := 1/2) (y := 2)
    (hrd.trans_le (radius_mono hr hd (by norm_num)))
    (hrd.trans_le (radius_mono hr hd (by norm_num))) (by norm_num) (by norm_num)
    hq₁ hq₂ (fun z => (hu z).1) (fun z => (hu z).2.1)
  have sh (z) : Smooth n L (H z) := fun X hx => (hg X hx).smooth _
  have sf (z) : Smooth n L (F z) := fun X hx => (hf X hx).smooth _
  have diff (star : Bool) (h : ℝ) (z : ℂ)
      (hf' : normAt star n L h κ (F z) ≤ ENNReal.ofReal B)
      (hg' : normAt star n L h κ (H z) ≤ ENNReal.ofReal B) :
      normAt star n L h κ (F z - H z) ≤ ENNReal.ofReal (B+B) :=
    (normAt_sub star (sf z) (sh z)).trans ((add_le_add hf' hg').trans_eq
      (ENNReal.ofReal_add hb hb).symm)
  have h₁ := truncate (F := fun z => F z - H z) (Q := J) (m := 3)
    hs hl hh ht hr hd (add_nonneg hb hb) hk.le (fun X hx => (hf X hx).sub (hg X hx)) hj hv'
    (a := 3/16) (b := 11/16) (x := 9/16) (y := 33/16)
    hrd (hrd.trans_le (radius_mono hr hd (by norm_num))) (by norm_num) (by norm_num)
    hj₁ hj₂ (fun z hz => diff false h z ((hu z).2.2.1 hz)
      ((hu z).1 (hz.trans (radius_mono hr hd (by norm_num)))))
    (fun z hz => diff true t z ((hu z).2.2.2 hz)
      ((hu z).2.1 (hz.trans (radius_mono hr hd (by norm_num)))))
  rw [show (1/4:ℝ) * ((↑(2+1:ℕ)):ℝ) = 3/4 by norm_num,
    show (11/12:ℝ) * ((↑(2+1:ℕ)):ℝ) = 11/4 by norm_num] at h₀
  rw [show (3/16:ℝ) * ((↑(3+1:ℕ)):ℝ) = 3/4 by norm_num,
    show (11/16:ℝ) * ((↑(3+1:ℕ)):ℝ) = 11/4 by norm_num] at h₁
  have a := errorPrice_nn 2 hr hb hc
  have b := errorPrice_nn 3 hr (add_nonneg hb hb) hk.le
  exact ⟨combine a b hk hd.1 (delta_estimate false (h := h) (κ := κ)
      (sf 1) (sh 1) hq hj hT le_rfl h₀.1 h₁.1 ht₁),
    combine a b hk hd.1 (delta_estimate true (h := t) (κ := κ)
      (sf 1) (sh 1) hq hj hT le_rfl h₀.2 h₁.2 ht₂)⟩

end
end ConformalPhi4.BMS.Order.Interpolation
