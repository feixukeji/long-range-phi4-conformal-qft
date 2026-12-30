import ConformalPhi4.UV.Marked.Pieces

/-! 一致指数矩只需单位积分核的每个固定倍数有界。常数阈值
与比较方案、磨光核、临界参数及检验族无关。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {R K M : ℝ}

def SmallPatch (L : ℕ) :=
  ∃ K : ℝ, Lip K kernel ∧ 4 * volume.real (region 1) * K ≤ (L:ℝ)^(1/4:ℝ)

theorem small_patch : ∀ᶠ L : ℕ in atTop, SmallPatch L := by
  obtain ⟨K,hk⟩ := kernel_lip
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  exact (ht.eventually_ge_atTop (4 * volume.real (region 1) * K)).mono fun _ h => ⟨K,hk,h⟩

theorem SmallPatch.remainder (h : SmallPatch P.L) (he : 0 < e)
    {f : Test} (hf : Lip M f) (y : R3) :
    Lip M (remainder P.L (coeff 1 P.L (scalingDimension e)) f y) := by
  obtain ⟨K,hk,hK⟩ := h
  have hl := zero_lt_one.trans P.L1
  have hd : scalingDimension e ≤ 3/4 := by unfold scalingDimension; linarith
  refine (rem_lip hk hf hl (coeff_nn _ _ hl) y).mono
    (mul_le_of_le_one_left hf.nonneg ?_)
  rw [← div_eq_mul_inv,div_le_iff₀ hl,one_mul,coeff]
  calc
    _ = 4 * volume.real (region 1) * K * (P.L:ℝ)^scalingDimension e := by ring
    _ ≤ (P.L:ℝ)^(1/4:ℝ)*(P.L:ℝ)^(3/4:ℝ) :=
      mul_le_mul hK (Real.rpow_le_rpow_of_exponent_le P.L1.le hd)
        (Real.rpow_pos_of_pos hl _).le (Real.rpow_pos_of_pos hl _).le
    _ = P.L := by rw [← Real.rpow_add hl]; norm_num

lemma ProbeBounds.kernel_bound (h : ProbeBounds H O) (M : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ A, ∀ n, ∀ f : Test, Lip M f → ∀ y : R3, bareLimit H O n ((2*c*f y) • kernel) ≤ A := by
  obtain ⟨A,hA⟩ := h.interval (2*c*M)
  refine ⟨A,fun n f hf y => hA n _ ?_⟩
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*c)]
  exact mul_le_mul_of_nonneg_left (hf.val y) (by positivity)

theorem ProbeBounds.unit (h : ProbeBounds H O) (hs : SmallPatch P.L) (he : 0 < e) (M : ℝ) :
    ∃ B > (0:ℝ), ∀ n, ∀ f, InBall 1 f → Lip M f → bareLimit H O n f ≤ B := by
  obtain ⟨C,hC,hc⟩ := fixed_bound H O 0 1 M
  obtain ⟨A,hA⟩ := h.kernel_bound M (coeff_nn 1 (scalingDimension e) (zero_lt_one.trans P.L1))
  refine ⟨max C A,hC.trans_le (le_max_left ..),fun n => ?_⟩
  induction n with
  | zero =>
    intro f hf hm
    exact (le_abs_self _).trans ((hc f hf hm.val).1.trans (le_max_left ..))
  | succ n ih =>
    intro f hf hm
    exact patch_le H O zero_le_one hf fun y =>
      patch_split H O ((hA n _ hm y).trans (le_max_right ..))
        (ih _ (rem_ball _ _ _ _) (hs.remainder he hm y))

theorem ProbeBounds.ball (h : ProbeBounds H O) (hs : SmallPatch P.L) (he : 0 < e)
    (R M : ℝ) (hr : 0 ≤ R) :
    ∃ B > (0:ℝ), ∀ n, ∀ f, InBall R f → Lip M f → bareLimit H O n f ≤ B := by
  obtain ⟨K,hk⟩ := kernel_lip
  have hl := zero_lt_one.trans P.L1
  have hc := coeff_nn R (scalingDimension e) hl
  obtain ⟨A,hA⟩ := h.kernel_bound M hc
  obtain ⟨B,hB,hb⟩ := h.unit hs he (4*coeff R P.L (scalingDimension e)*K*(P.L:ℝ)⁻¹*M)
  obtain ⟨C,hC,hc'⟩ := fixed_bound H O 0 R M
  refine ⟨max C (max A B),hC.trans_le (le_max_left ..),fun n f hf hm => ?_⟩
  cases n with
  | zero => exact (le_abs_self _).trans ((hc' f hf hm.val).1.trans (le_max_left ..))
  | succ n =>
    exact (patch_le H O hr hf fun y =>
      patch_split H O ((hA n _ hm y).trans (le_max_left A B))
        ((hb n _ (rem_ball _ _ _ _) (rem_lip hk hm hl hc y)).trans (le_max_right ..))).trans
          (le_max_right ..)

theorem ProbeBounds.bounded (h : ProbeBounds H O) (hs : SmallPatch P.L) (he : 0 < e) :
    Bounded H O := by
  intro R M _
  obtain ⟨C,hC,hc⟩ := h.ball hs he |R| (2*(3*M)) (abs_nonneg _)
  refine ⟨C+C+1,by positivity,fun n f hf => ?_⟩
  obtain ⟨hr,hl⟩ := lip_of_test hf
  have hb : InBall |R| f := fun x hx => hr x ((le_abs_self _).trans_lt hx)
  have hh (t : ℝ) (ht : |t| = 2) : bareLimit H O n (t • f) ≤ C :=
    hc n _ (hb.smul t) (by rw [← ht]; exact hl.smul t)
  have hu := (value_limit H O n (hb.smul 2).compact).add
    (value_limit H O n (hb.smul (-2)).compact)
  exact hu.eventually_le_const
    ((add_le_add (hh _ (by norm_num)) (hh _ (by norm_num))).trans_lt (lt_add_one _))

theorem probeBounds_of_tendsto (h : ∀ a : ℝ, ∃ b,
    Tendsto (fun n => bareLimit H O n (a • kernel)) atTop (𝓝 b)) :
    ProbeBounds H O := by
  intro a
  obtain ⟨b,hb⟩ := h a
  obtain ⟨B,hB⟩ := hb.bddAbove_range
  exact ⟨B,fun n => hB (Set.mem_range_self n)⟩

end
end ConformalPhi4.Flow.FC.UV.Marked
