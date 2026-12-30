import ConformalPhi4.UV.Marked.LayerTail

/-! 将相互作用下的源截在第 n+d 层，仍按原深度 j 积分。
差值对 n、j 一致为 O(2⁻ᵈ)。 -/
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

lemma Supported.times (hu : Supported O i r u M) {a : ℝ} (ha : |a| ≤ 2) :
    Supported O i r (a • u) (2*M) := by
  constructor
  · intro x hx
    rw [map_smul]
    exact mul_eq_zero_of_right a (hu.off x hx)
  intro b hb x
  rw [map_smul,map_smul]
  change |a * (pa b (O.scale i u) : E3 → ℝ) x| ≤ _
  rw [abs_mul]
  exact mul_le_mul ha (hu.jet _ hb _) (abs_nonneg _) zero_le_two

lemma two_active (P : Plan N) (h : n < j) : anchor n 2 ⊆ act (boxes P.L j) n := by
  intro x hx
  obtain ⟨he,hp⟩ := mem_anchor.mp hx
  refine mem_act.mpr ⟨he,?_⟩
  rw [boxes,if_pos h.le]
  have hl := P.L180
  have hu : (2:ℤ) ≤ (11*(P.L:ℤ))^(j-n) := by
    exact (by omega : (2:ℤ) ≤ 11*(P.L:ℤ)).trans (le_self_pow₀ (by omega) (by omega))
  exact Fintype.mem_piFinset.mpr fun k => mem_Icc.mpr (abs_le.mp
    ((hp k).trans (by simpa using hu)))

def denom (H : Ready W w e) (O : Orbit P e) (j l : ℕ) :=
  let v := H.volumeData O
  v.B.Zi (boxes P.L j) v.B.V l 0

def prefixValue (H : Ready W w e) (O : Orbit P e) (n j l i : ℕ) (f : Test) :=
  total (H.volumeData O) j (source P.L (scalingDimension e) n f) (insertionShift H O n i f)
    1 l 0 / denom H O j l

lemma prefix_full (H : Ready W w e) (O : Orbit P e) (n : ℕ) (hf : HasCompactSupport f) :
    ∀ᶠ j in atTop, value H O n j f = prefixValue H O n j j j f := by
  let v := H.volumeData O
  filter_upwards [terminal H O n hf] with j hj
  have hz := Bulk.Zi_eq v.fl v.est v.sm.s156.κ_nonneg v.sm.s156.p_nonneg v.R2
    (boxes_levels P.odd P.L180 j) v.B.nice_V (fun _ _ => rfl) j
  rw [hj,prefixValue,total,denom,one_smul,add_zero]
  erw [hz,hz,mul_div_assoc,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  simp only [gain,one_pow,one_mul,source_eq]
  rfl

lemma shell_max (H : Ready W w e) (O : Orbit P e) (hf : InBall 1 f) (hh : Fluct O)
    {d l : ℕ} (hd : n+d < l) (hl : l ≤ j) (a : ℝ) (ha : |a| ≤ 2) :
    total (H.volumeData O) j (source P.L (scalingDimension e) n f)
        (shellShift H O n (n+d) f) (a*(toll d)⁻¹) l 0 ≤
      momentCost H O f 1 (2 * ∑ b ∈ mi 6, shellCost O f b) * denom H O j l := by
  let i := n+d+1
  let y := shellShift H O n (n+d) f
  let t := a*(toll d)⁻¹
  let C := ∑ b ∈ mi 6, shellCost O f b
  have hs : Supported O i 1 (t • y) (2*C) := by
    unfold t; rw [← smul_smul]; exact (shell_supported H O hf n d).times ha
  have hs' : Supported O i 1 (|t| • y) (2*C) := by
    unfold t; rw [abs_mul,abs_of_pos (inv_pos.mpr (toll_pos d)),← smul_smul]
    exact (shell_supported H O hf n d).times (by rwa [abs_abs])
  have hw : |t| * amp P e n ≤ 4 * amp P e i := by
    unfold t i
    rw [abs_mul,abs_of_pos (inv_pos.mpr (toll_pos d)),mul_assoc,amp_add P e (n+d) 1]
    exact (mul_le_mul ha (toll_bound O n d)
      (mul_nonneg (inv_pos.mpr (toll_pos d)).le (amp_pos ..).le) zero_le_two).trans
      (by have h₁ := amp_ge O 1; norm_num at h₁
          nlinarith only [mul_le_mul_of_nonneg_left h₁ (amp_pos P e (n+d)).le])
  have hg := hs'.gain_bound hf.compact (abs_nonneg t) hw
  rw [gain,sq_abs] at hg
  obtain ⟨hp,hb⟩ := hs.bound H hh (by unfold i; omega) hd hl (last_anchor P (hd.trans_le hl))
  have hz := zCost_pos H O 1 (2*C)
  rw [total,add_zero,momentCost,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right hg (mul_nonneg (by positivity) hp.le))

theorem source_increment (H : Ready W w e) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hh : Fluct O) (hf : InBall 1 f) :
    ∃ B ≥ (0:ℝ), ∀ n ≥ 1, ∀ j l d : ℕ, n+d < l → l ≤ j →
      |prefixValue H O n j l (n+d+1) f - prefixValue H O n j l (n+d) f| ≤ toll d * B := by
  obtain ⟨M,hM⟩ := initial_supported H hj hg hf
  let C := ∑ b ∈ mi 6, shellCost O f b
  let T := max 1 (max (momentCost H O f 2 (2*M)) (momentCost H O f 1 (2*C)))
  have ht : 1 ≤ T := le_max_left ..
  refine ⟨T+(T+T),by linarith,fun n hn j l d hd hl => ?_⟩
  let v := H.volumeData O
  let q := source P.L (scalingDimension e) n f
  let Z := denom H O j l
  have hj' : n < j := by omega
  have ha := two_active P hj'
  have hp : 0 < Z := ((hM n).bound H hh hn (by omega : n ≤ l) hl ha).1
  have hs (k : ℕ) (hk : n+k < l) (a : ℝ) (ha : |a| ≤ 2) :=
    (shell_max H O hf hh hk hl a ha).trans (mul_le_mul_of_nonneg_right
      (show momentCost H O f 1 (2*C) ≤ T from (le_max_right ..).trans (le_max_right ..)) hp.le)
  have hh₁ : Supported O n 2 ((4:ℝ) • insertionShift H O n n f) (2*M) := by
    rw [show (4:ℝ)=2*2 by norm_num,← smul_smul]
    exact (hM n).times (by norm_num)
  have ht' := hh₁.total H hh hn (by omega : n ≤ l) hl ha hf.compact (by norm_num) (n := n) le_rfl
  have hu := prefix_two v (raw_seen hf H O hj') hl (n := n)
    (ht'.trans (mul_le_mul_of_nonneg_right
      (show momentCost H O f 2 (2*M) ≤ T from (le_max_left ..).trans (le_max_right ..)) hp.le))
    (fun l hl => hs l hl 2 (by norm_num)) (le_mul_of_one_le_left hp.le ht) d hd.le
  have hb : toll d ≤ 1/2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hv := layer_diff v (hd.trans_le hl) (raw_seen hf H O hj') (toll_pos d) hb l hd 0
  have h₁ := hs d hd 1 (by norm_num)
  have h₂ := hs d hd (-1) (by norm_num)
  rw [one_mul] at h₁
  rw [neg_one_mul] at h₂
  rw [prefixValue,prefixValue,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hv.trans ((mul_le_mul_of_nonneg_left (add_le_add hu (add_le_add h₁ h₂))
    (toll_pos _).le).trans_eq (by unfold Z denom; ring))

theorem source_tail (H : Ready W w e) (hj : ReferenceShell O D J)
    (hg : O.S.D.g = D.bump) (hh : Fluct O) (hf : InBall 1 f) :
    ∃ B ≥ (0:ℝ), ∀ n ≥ 1, ∀ j l d : ℕ, n+d ≤ l → l ≤ j →
      |prefixValue H O n j l l f - prefixValue H O n j l (n+d) f| ≤ (1/2)^d * B := by
  obtain ⟨B,hB,h⟩ := source_increment H hj hg hh hf
  refine ⟨B,hB,fun n hn j l d hd hl => ?_⟩
  have hu (k : ℕ) (hk : k ≤ l-n) :
      |prefixValue H O n j l l f - prefixValue H O n j l (n+k) f| ≤ (1/2)^k * B := by
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [Nat.add_sub_of_le (by omega : n ≤ l),sub_self,abs_zero]; positivity
    | of_succ k hk ih =>
      refine (abs_sub_le _ (prefixValue H O n j l (n+k+1) f) _).trans
        ((add_le_add ih (h n hn j l k (by omega) hl)).trans ?_)
      rw [toll,pow_succ _ (k+1),pow_succ _ k]
      linarith only [mul_nonneg (by positivity : 0 ≤ (1/2:ℝ)^k) hB]
  exact hu d (by omega)

end
end ConformalPhi4.Flow.FC.UV.Marked
