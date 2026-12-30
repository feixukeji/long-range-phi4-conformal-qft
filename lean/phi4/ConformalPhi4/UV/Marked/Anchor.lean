import ConformalPhi4.UV.Marked.Interaction

/-! 固定观察层的锚区。零末场与任意背景下，移位的支集在
合并区内，不会碰到早先冻结的块。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {L r n j : ℕ} {R : ℝ} {f : Test}

def anchor (n r : ℕ) := (box 0 r).image (Blk.mk n)

lemma mem_anchor {x : Blk} : x ∈ anchor n r ↔ x.lev = n ∧ ∀ k, |x.pos k| ≤ r := by
  simp only [anchor,mem_image,mem_box,Pi.zero_apply,sub_zero]
  constructor
  · rintro ⟨p,h,rfl⟩; exact ⟨rfl,h⟩
  rintro ⟨he,hp⟩
  exact ⟨x.pos,hp,Blk.ext he.symm rfl⟩

lemma anchor_active (hl : 180 ≤ L) (n r : ℕ) :
    ∀ᶠ j in atTop, anchor n r ⊆ act (boxes L j) n := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℤ) < 11*L by omega)).comp
    (tendsto_sub_atTop_nat n)
  filter_upwards [eventually_ge_atTop n,ht.eventually_ge_atTop (r:ℤ)] with j hj hr x hx
  obtain ⟨he,hb⟩ := mem_anchor.mp hx
  refine mem_act.mpr ⟨he,?_⟩
  rw [boxes,if_pos hj]
  exact Fintype.mem_piFinset.mpr fun k => mem_Icc.mpr (abs_le.mp ((hb k).trans hr))

lemma origin_in (ho : Odd L) (hl : 180 ≤ L) (ha : anchor n r ⊆ act (boxes L j) n) :
    (⟨0,0⟩ : Blk) ∈ act (boxes L j) 0 ∧ yv L (boxes L j) ⟨0,0⟩ n ∈ anchor n r := by
  have he : par L 0 = 0 := by
    funext k; simp only [par,Pi.zero_apply,zero_add]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hz : (up (L := L))^[n] ⟨0,0⟩ = ⟨n,0⟩ := by
    clear ha
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,up,he]
  have h₀ : (⟨0,0⟩ : Blk) ∈ act (boxes L j) 0 := by
    refine mem_act.mpr ⟨rfl,?_⟩
    simp only [boxes,zero_le,ite_true]
    exact Fintype.mem_piFinset.mpr (fun k => mem_Icc.mpr (by
      simp only [Pi.zero_apply,neg_nonpos]; constructor <;> positivity))
  have hx : (up (L := L))^[n] ⟨0,0⟩ ∈ anchor n r := by
    rw [hz]; exact mem_anchor.mpr ⟨rfl,by simp⟩
  exact ⟨h₀,by rw [Bulk.yv_iter (boxes_levels ho hl j) h₀ n (ha hx)]; exact hx⟩

lemma shift_off (H : Ready W w e) (O : Orbit P e) (n : ℕ) (hf : HasCompactSupport f)
    (hr : InBall R f) {x : E3} (hx : R+1 < ‖x‖) :
    (physicalShift H O n n f : E3 → ℝ) x = 0 := by
  erw [shift_formula H O n 0 hf,cvl_apply (physical_cs H O n 0)]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  change _ * f (euclid (x-z)) = 0
  by_cases hz : 1 ≤ ‖z‖
  · erw [physical_support H O n 0 (by simpa using hz),zero_mul]
  have he : R < ‖x-z‖ := by linarith [norm_sub_norm_le x z]
  rw [hr (euclid (x-z)) (he.trans_le (toLp_ge _)),mul_zero]

lemma lv_shift (H : Ready W w e) (O : Orbit P e) (n : ℕ) (f : Test) :
    lv (H.volumeData O).P P.L n (insertionShift H O n n f) =
      physicalShift H O n n f := by
  rw [lv,physicalShift,Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_natCast]
  rfl

lemma shift_pinned (H : Ready W w e) (O : Orbit P e) (n : ℕ) (hf : HasCompactSupport f)
    (hr : InBall R f) (hb : R+2 ≤ (r:ℝ)) {x : Blk} (hx : x.lev = n)
    (hp : (fld (H.volumeData O).P P.L P.odd).p x (insertionShift H O n n f) ≠ 0) :
    x ∈ anchor n r := by
  refine mem_anchor.mpr ⟨hx,fun k => ?_⟩
  by_contra! hn
  apply hp
  change pn _ _ _ _ = 0
  rw [pn_apply,hx,lv_shift]
  refine mul_eq_zero_of_right _ (le_antisymm (C2_le _ le_rfl fun a _ z hz => ?_) (apply_nonneg _ _))
  let S := {z : E3 | R+1 < ‖z‖}
  have hs : IsOpen S := isOpen_lt continuous_const continuous_norm
  have ha : ∀ z ∈ S, (physicalShift H O n n f : E3 → ℝ) z = 0 :=
    fun _ hz => shift_off H O n hf hr hz
  rw [pa_loc hs a ha z ?_,abs_zero]
  have hg : (r:ℝ) < |(x.pos k:ℝ)| := by exact_mod_cast hn
  have ht := (mem_cube.mp hz) k
  have hv : |z k| ≤ ‖z‖ := norm_le_pi_norm z k
  change R+1 < ‖z‖
  rw [abs_sub_comm] at ht
  linarith [abs_sub_abs_le_abs_sub (x.pos k:ℝ) (z k)]

lemma frozen_zero {F : Fld Sm L} {u : Sm} {Ω : ℕ → Finset Pos} (h : Levels L Ω)
    (hu : ∀ x : Blk, x.lev = n → F.p x u ≠ 0 → x ∈ act Ω n) {x : Blk}
    (hx : x ∈ fz L Ω n) : F.p x u = 0 := by
  have ha : ∀ k ≤ n, ∀ x : Blk, x.lev = k → F.p x u ≠ 0 → x.pos ∈ Ω k := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact fun x he hp => (mem_act.mp (hu x he hp)).2
    | of_succ k hk ih =>
      intro x he hp
      have hp' : F.p (up (L := L) x) u ≠ 0 :=
        ne_of_gt ((lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hp)).trans_le (F.p_up x u))
      exact h.child (ih _ (by simp [up,he]) hp')
  obtain ⟨hl,_,hn⟩ := mem_fz.mp hx
  by_contra hp
  exact hn (ha (x.lev+1) hl (up (L := L) x) rfl
    (ne_of_gt ((lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hp)).trans_le (F.p_up x u))))

theorem shift_local (H : Ready W w e) (O : Orbit P e) (n : ℕ) (hf : HasCompactSupport f)
    (hr : InBall R f) (hb : R+2 ≤ (r:ℝ)) (ha : anchor n r ⊆ act (boxes P.L j) n) :
    ∀ x ∈ tl P.L (boxes P.L j) n, x ∉ anchor n r →
      (fld (H.volumeData O).P P.L P.odd).p x (insertionShift H O n n f) = 0 := by
  intro x hx hn
  rcases mem_tl.mp hx with hx|hx
  · exact frozen_zero (boxes_levels P.odd P.L180 j)
      (fun _ he hp => ha (shift_pinned H O n hf hr hb he hp)) hx
  exact Classical.byContradiction fun hp => hn (shift_pinned H O n hf hr hb (mem_act.mp hx).1 hp)

end
end ConformalPhi4.Flow.FC.UV.Marked
