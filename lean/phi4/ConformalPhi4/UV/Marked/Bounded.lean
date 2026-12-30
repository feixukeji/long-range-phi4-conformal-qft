import ConformalPhi4.UV.Marked.ShellCost

/-! 实指数矩：先合并 n 层，再用凸性分配其余各层的源。
全程应用同一个内部胞腔的配分函数，未用轨道逼近或周期律。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset
attribute [local irreducible] Dg
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {n i j r : ℕ} {D : DCutoff} {J : O.S.rg.Shell} {f : Test}
  {M t : ℝ} {u : Sm}

def momentCost (H : Ready W w e) (O : Orbit P e) (f : Test) (r : ℕ) (M : ℝ) :=
  Real.exp (4 * Volume.mass (f ∘ euclid) * M / 2) * (2^17 * zCost H O r M)

lemma Supported.total {l : ℕ} (hu : Supported O i r (t • u) M)
    (H : Ready W w e) (hh : Fluct O) (hi : 1 ≤ i) (hj : i ≤ l) (hl : l ≤ j)
    (ha : anchor i r ⊆ act (boxes P.L j) i)
    (hf : HasCompactSupport f) (ht : 0 ≤ t) (hw : t * amp P e n ≤ 4 * amp P e i) :
    let v := H.volumeData O
    let Z := v.B.Zi (boxes P.L j) v.B.V l
    Marked.total v j (source P.L (scalingDimension e) n f) u t l 0 ≤ momentCost H O f r M * Z 0 := by
  intro v Z
  obtain ⟨hp,hb⟩ := hu.bound H hh hi hj hl ha
  have hn : 0 < zCost H O r M := zCost_pos ..
  rw [Marked.total,add_zero,momentCost,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (hu.gain_bound hf ht hw)
      (mul_nonneg (by positivity) hp.le))

lemma last_anchor (P : Plan N) (h : i ≤ j) : anchor i 1 ⊆ act (boxes P.L j) i := by
  intro x hx
  obtain ⟨he,hp⟩ := mem_anchor.mp hx
  refine mem_act.mpr ⟨he,?_⟩
  rw [boxes,if_pos h]
  have hl := P.L180
  exact Fintype.mem_piFinset.mpr fun k => mem_Icc.mpr (abs_le.mp
    ((hp k).trans (by push_cast; exact one_le_pow₀ (by omega))))

lemma initial_supported (H : Ready W w e) (hj : ReferenceShell O D J)
    (hd : O.S.D.g = D.bump) (hf : InBall 1 f) :
    ∃ M, ∀ n, Supported O n 2 ((2:ℝ) • insertionShift H O n n f) M := by
  obtain ⟨_,B,hB⟩ := boundedTest_of_compact hf.compact
  obtain ⟨C,hC,hc⟩ := bands_integral hj hd
  refine ⟨2 * (C*B + D.massD [] * B),fun n => ?_⟩
  have he : O.scale n ((2:ℝ) • insertionShift H O n n f) =
      (2:ℝ) • physicalShift H O n n f := by
    rw [map_smul,← lv_shift]; rfl
  constructor
  · intro x hx
    rw [he]
    change 2 * (physicalShift H O n n f : E3 → ℝ) x = 0
    rw [shift_off H O n hf.compact hf (by push_cast at hx; linarith),mul_zero]
  intro a ha x
  rw [he,map_smul]
  change |2 * (pa a (physicalShift H O n n f) : E3 → ℝ) x| ≤ _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left
    (initial_bound H (D := D) (O := O) (fun i => (hc i).2) hC hB n ha x) zero_le_two

theorem unit_moment (H : Ready W w e) (hj : ReferenceShell O D J)
    (hd : O.S.D.g = D.bump) (hh : Fluct O) (hf : InBall 1 f) :
    ∃ B, ∀ n, bareLimit H O n f ≤ B := by
  obtain ⟨M,hM⟩ := initial_supported H hj hd hf
  let C := ∑ a ∈ mi 6, shellCost O f a
  let A := max (momentCost H O f 2 M) (momentCost H O f 1 C)
  let B := max (bareLimit H O 0 f) (max 1 A)
  refine ⟨B,fun n => ?_⟩
  by_cases hn : n = 0
  · rw [hn]; exact le_max_left ..
  have h₀ : 1 ≤ B := (le_max_left _ _).trans (le_max_right ..)
  have h₁ : momentCost H O f 2 M ≤ B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right ..))
  have h₂ : momentCost H O f 1 C ≤ B :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right ..))
  apply le_of_tendsto (value_limit H O n hf.compact)
  filter_upwards [eventually_gt_atTop n,anchor_active P.L180 n 2,value_eq H O n hf.compact,
    front H O n hf.compact] with j hnj ha he hfront
  let v := H.volumeData O
  let q := source P.L (scalingDimension e) n f
  let Z := v.B.Zi (boxes P.L j) v.B.V j
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hp : 0 < Z 0 := ((hM n).bound H hh hn' hnj.le le_rfl ha).1
  have ht : total v j q (offset v j q) 1 j 0 ≤ B * Z 0 := by
    refine combine v (raw_seen hf H O hnj) hnj.le ?_ ?_
      (le_mul_of_one_le_left hp.le h₀)
    · exact ((hM n).total H hh hn' hnj.le le_rfl ha hf.compact zero_le_two
        (n := n) (by linarith [amp_pos P e n])).trans (mul_le_mul_of_nonneg_right h₁ hp.le)
    intro d h
    have hx : (toll d)⁻¹ * amp P e n ≤ 4 * amp P e (n+d+1) := by
      refine (toll_bound O n d).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [amp_add P e (n+d) 1]
      exact le_mul_of_one_le_right (amp_pos ..).le (by
        have := amp_ge O 1; norm_num at this; linarith)
    exact ((shell_supported H O hf n d).total H hh (by omega) h le_rfl (last_anchor P h)
      hf.compact (inv_pos.mpr (toll_pos _)).le hx).trans (mul_le_mul_of_nonneg_right h₂ hp.le)
  rw [he]
  have ez : v.B.ZO (boxes P.L j) v.B.V (fun φ => Real.exp (observe P e n f φ)) j 0 =
      total v j q (offset v j q) 1 j 0 := by
    have hz := hfront j le_rfl 0
    have hs := Bulk.Zi_eq v.fl v.est v.sm.s156.κ_nonneg v.sm.s156.p_nonneg v.R2
      (boxes_levels P.odd P.L180 j) v.B.nice_V (fun _ _ => rfl) j
    have h₀' : observe P e n f 0 = 0 := by
      unfold observe ell
      exact integral_eq_zero_of_ae (ae_of_all _ fun _ => zero_mul _)
    rw [h₀',add_zero,add_zero] at hz
    rw [total,one_smul,add_zero]
    erw [hs]
    simp only [gain,one_pow,one_mul]
    unfold q
    rw [source_eq]
    exact hz
  exact (div_le_iff₀ hp).mpr (ez.le.trans ht)

theorem bounded (H : Ready W w e) (hj : ReferenceShell O D J)
    (hd : O.S.D.g = D.bump) (hh : Fluct O) (hs : SmallPatch P.L) :
    Bounded H O := by
  have h : ProbeBounds H O := fun t => unit_moment H hj hd hh (kernel_ball.smul t)
  exact h.bounded hs O.S.sm.range.1

theorem bounded_eventually {t : ℝ → ℝ} (hm : Matched D t N) :
    ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {W : Thresholds P} {w : Weights} (H : Ready W w ε)
        (O : Orbit P ε), O.S.D.g = t ε • D.bump → 0 < t ε → Bounded H O := by
  filter_upwards [small_patch] with L hl P hP hp
  filter_upwards [fluct_eventually hp] with ε he
  intro W w H O hg ht
  obtain ⟨J,hj⟩ := hm.reference O hg ht
  exact bounded H hj hg (he O) (hP.symm ▸ hl)

end
end ConformalPhi4.Flow.FC.UV.Marked
