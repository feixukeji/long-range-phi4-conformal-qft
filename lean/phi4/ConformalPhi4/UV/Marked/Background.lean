import ConformalPhi4.UV.Marked.Continue

/-! 在任意中间层加入一个确定背景，之后正常积分到零末场。
界只用加入时的支集和该层坐标的 C⁶ 大小。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Fld
attribute [local irreducible] Dg
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {L r n j : ℕ} {u : Sm} {M : ℝ}

theorem Fluct.control (h : Fluct O) (H : Ready W w e) : Control (doubleBulk O.bulk) w.M₁ :=
  ⟨double_flow O.isFlow,_,_,_,_,_,_,_,_,_,_,_,h.est H,h.estT H,H.rad,H.tree,H.insert,
    _,_,H.terminal,double_reg_zero O W⟩

structure Supported (O : Orbit P e) (n r : ℕ) (u : Sm) (M : ℝ) : Prop where
  off : ∀ x, (r:ℝ)+1/4 < ‖x‖ → (O.scale n u : E3 → ℝ) x = 0
  jet : ∀ a ∈ mi 6, ∀ x, |(pa a (O.scale n u) : E3 → ℝ) x| ≤ M

lemma Supported.pinned (hu : Supported O n r u M) {x : Blk}
    (hx : x.lev = n) (hp : O.fldO.p x u ≠ 0) : x ∈ anchor n r := by
  refine mem_anchor.mpr ⟨hx,fun k => ?_⟩
  by_contra! hn
  apply hp
  change pn _ _ _ _ = 0
  rw [pn_apply,hx]
  refine mul_eq_zero_of_right _ (le_antisymm (C2_le _ le_rfl fun a _ z hz => ?_) (apply_nonneg _ _))
  let S := {z : E3 | (r:ℝ)+1/4 < ‖z‖}
  have hs : IsOpen S := isOpen_lt continuous_const continuous_norm
  have ha : ∀ z ∈ S, (O.scale n u : E3 → ℝ) z = 0 := fun _ hz => hu.off _ hz
  erw [pa_loc hs a ha z ?_,abs_zero]
  have hg : (r:ℝ)+1 ≤ |(x.pos k:ℝ)| := by exact_mod_cast (show (r:ℤ)+1 ≤ |x.pos k| by omega)
  have ht := (mem_cube.mp hz) k
  have hv : |z k| ≤ ‖z‖ := norm_le_pi_norm z k
  change (r:ℝ)+1/4 < ‖z‖
  rw [abs_sub_comm] at ht
  linarith [abs_sub_abs_le_abs_sub (x.pos k:ℝ) (z k)]

lemma Supported.loc (hu : Supported O n r u M) (ha : anchor n r ⊆ act (boxes P.L j) n) :
    ∀ x ∈ tl P.L (boxes P.L j) n, x ∉ anchor n r → O.fldO.p x u = 0 := by
  intro x hx hn
  rcases mem_tl.mp hx with hx|hx
  · exact frozen_zero (boxes_levels P.odd P.L180 j)
      (fun _ he hp => ha (hu.pinned he hp)) hx
  exact by_contra fun hp => hn (hu.pinned (mem_act.mp hx).1 hp)

lemma Supported.energy (hu : Supported O n r u M) (ha : anchor n r ⊆ act (boxes P.L j) n)
    (X : Finset Blk) (hx : X ⊆ tl P.L (boxes P.L j) n) :
    ∑ x ∈ X, O.fldO.Q x u ≤ initialEnergy P r M := by
  have hz (x) (h : x ∈ X) (hne : O.fldO.Q x u ≠ 0) : x ∈ anchor n r := by
    by_contra hn
    exact hne ((O.fldO.Q_loc x u 0 (by rw [sub_zero]; exact hu.loc ha x (hx h) hn)).trans (O.Q0 x))
  rw [← sum_filter_of_ne hz]
  refine (sum_le_sum_of_subset_of_nonneg
    (show X.filter (· ∈ anchor n r) ⊆ anchor n r from fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ => O.fldO.Q_nonneg _ _)).trans ?_
  rw [initialEnergy,← anchor_size n r,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  change P.κ * (∑ a ∈ (mi 6).filter (· ≠ 0), qI x (pa a ∘ₗ O.scale x.lev) u) ≤ _
  refine mul_le_mul_of_nonneg_left ?_ P.κp.le
  refine le_trans (b := ∑ _a ∈ (mi 6).filter (· ≠ 0), M^2) ?_ ?_
  · refine sum_le_sum fun a ha => ?_
    rw [(mem_anchor.mp hx).1,qI,LinearMap.comp_apply]
    have hi : IntegrableOn (fun _ => M^2) (cb x) := integrableOn_const (by simp [cb_vol])
    refine (integral_mono (sq_int x _) hi fun y =>
      sq_le_sq.mpr ((hu.jet a (mem_filter.mp ha).1 y).trans (le_abs_self _))).trans_eq ?_
    simp [Measure.real]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (sq_nonneg _)

def zCost (H : Ready W w e) (O : Orbit P e) (r : ℕ) (M : ℝ) :=
  Real.exp (2*initialEnergy P r M) * unitPrice (H.volumeData O) (box 0 r).card + 1

lemma zCost_pos (H : Ready W w e) (O : Orbit P e) (r : ℕ) (M : ℝ) :
    0 < zCost H O r M := by unfold zCost unitPrice; positivity

lemma kv_double {F : Fld Sm L} (B : Bulk F) (Ω : ℕ → Finset Pos) (n : ℕ) :
    (doubleBulk B).Kv Ω (doubleBulk B).V n = B.Kv Ω B.V n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext Z φ
    rw [Bulk.Kv,Bulk.Kv,ih]; rfl

lemma zz_double {F : Fld Sm L} (B : Bulk F) (Ω : ℕ → Finset Pos) (n : ℕ) (φ : Sm) :
    (doubleBulk B).ZZ Ω (doubleBulk B).V n φ = B.ZZ Ω B.V n φ := by
  rw [Bulk.ZZ,kv_double]; rfl

lemma mark_double {F : Fld Sm L} (B : Bulk F) (Ω : ℕ → Finset Pos) (n : ℕ) (φ : Sm)
    (x : Blk) (a : Finset Blk → Sm → ℝ) :
    (doubleBulk B).InsZ Ω (doubleBulk B).V x n a φ = B.InsZ Ω B.V x n a φ := by
  unfold Bulk.InsZ Bulk.Kh
  rw [kv_double]; rfl

lemma Supported.rep (hu : Supported O n r u M) (H : Ready W w e)
    (hn : 1 ≤ n) (ha : anchor n r ⊆ act (boxes P.L j) n) :
    Represents (doubleBulk O.bulk) (boxes P.L j) ⟨0,0⟩ w.M₁ n u 0 (zCost H O r M) := by
  let v := H.volumeData O
  have h := boxes_levels P.odd P.L180 j
  obtain ⟨h₀,hy⟩ := origin_in P.odd P.L180 ha
  obtain ⟨ω,hw⟩ := shifted_ins v h H.insert.β_nonneg hn ha (anchor_poly P n r).1 ⟨0,0⟩ (hu.energy ha)
  rw [anchor_size] at hw
  have hw' := hw.mono (le_add_of_nonneg_right zero_le_one)
  refine ⟨_,ω,hw',fun φ => ?_⟩
  rw [zero_mul,add_zero,zz_double,mark_double]
  exact unit_identity v h h₀ (fun _ hx => mem_tl.mpr (Or.inr (ha hx))) hy (hu.loc ha) φ

lemma active_origin (ho : Odd L) (hl : 180 ≤ L) (j : ℕ) :
    (⟨0,0⟩ : Blk) ∈ act (boxes L j) 0 ∧ yv L (boxes L j) ⟨0,0⟩ j ∈ act (boxes L j) j := by
  have ha : anchor j 1 ⊆ act (boxes L j) j := by
    intro x hx
    obtain ⟨he,hp⟩ := mem_anchor.mp hx
    refine mem_act.mpr ⟨he,?_⟩
    rw [boxes,if_pos le_rfl,Nat.sub_self,pow_zero]
    exact Fintype.mem_piFinset.mpr fun k => mem_Icc.mpr (abs_le.mp (by simpa using hp k))
  obtain ⟨h₀,hy⟩ := origin_in ho hl ha
  exact ⟨h₀,ha hy⟩

theorem Supported.tail (hu : Supported O n r u M) (H : Ready W w e) (hf : Fluct O)
    (hn : 1 ≤ n) (ha : anchor n r ⊆ act (boxes P.L j) n)
    (d : ℕ) (hd : n+d ≤ j) :
    ∃ c, Represents (doubleBulk O.bulk) (boxes P.L j) ⟨0,0⟩ w.M₁ (n+d) u c
        ((1/2)^d * zCost H O r M) ∧
      |O.bulk.ZZ (boxes P.L j) O.bulk.V j u / O.bulk.ZZ (boxes P.L j) O.bulk.V j 0 - c| ≤
        2^17 * ((1/2)^d * zCost H O r M) := by
  have h := boxes_levels P.odd P.L180 j
  obtain ⟨h₀,hy⟩ := active_origin P.odd P.L180 j
  have hp := zCost_pos H O r M
  obtain ⟨c,hc⟩ := (hu.rep H hn ha).iterate (hf.control H) h h₀ hy hp d hd
  have ht := hc.tail (hf.control H) h h₀ (by omega) hd hy (by positivity)
  rw [zz_double,zz_double] at ht
  exact ⟨c,hc,ht⟩

theorem Supported.bound {l : ℕ} (hu : Supported O n r u M) (H : Ready W w e) (hf : Fluct O)
    (hn : 1 ≤ n) (hj : n ≤ l) (hl : l ≤ j) (ha : anchor n r ⊆ act (boxes P.L j) n) :
    let Z := O.bulk.Zi (boxes P.L j) O.bulk.V l
    0 < Z 0 ∧ Z u ≤ 2^17 * zCost H O r M * Z 0 := by
  intro Z
  have h := boxes_levels P.odd P.L180 j
  obtain ⟨h₀,hy⟩ := active_origin P.odd P.L180 j
  have hh := hu.rep H hn ha
  have ht := hh.tail (hf.control H) h h₀ hn hj (yv_down h h₀ hy l hl) (zCost_pos H O r M)
  have hs := Bulk.Zi_eq O.isFlow (O.est H.unit) H.tree.s156.κ_nonneg
    H.tree.s156.p_nonneg H.rad h O.bulk.nice_V (fun _ _ => rfl) l
  have hp : 0 < Z 0 := by
    let v := H.volumeData O
    change 0 < v.B.Zi (boxes P.L j) v.B.V l 0
    erw [partition]
    have hi : Integrable (fun φ => Real.exp (action v j φ)) (roll v j l) :=
      Integrable.of_bound (action_meas v j).exp.aestronglyMeasurable
        (cost v j) (ae_of_all _ (action_bound v j))
    simp only [add_zero]
    exact (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).mpr
      (by simp [Function.support,(Real.exp_pos _).ne'])
  refine ⟨hp,(div_le_iff₀ hp).mp ?_⟩
  unfold Z
  rw [hs,hs,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [sub_zero,zz_double,zz_double] at ht
  exact (le_abs_self _).trans ht

end
end ConformalPhi4.Flow.FC.UV.Marked
