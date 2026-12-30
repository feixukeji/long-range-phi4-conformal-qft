import ConformalPhi4.UV.Marked.Start

/-! 观察层输入的加权六阶射流和。先给定支集和检验函数的六阶界，
随后对观察层和盒深度同时一致。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical
attribute [local irreducible] Dg
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {J : O.S.rg.Shell} {f : Test} {r n j : ℕ} {R M C : ℝ}

lemma anchor_poly (P : Plan N) (n r : ℕ) : IsPoly P.L n (anchor n r) := by
  have he : anchor n r = (blocks r).image (blockAtLayer n) := by
    rw [anchor,blocks,image_image]; rfl
  rw [he]
  exact isPoly_blockAtLayer P.odd.pos (blocks_poly P.odd.pos _)

lemma anchor_size (n r : ℕ) : (anchor n r).card = (box 0 r).card :=
  card_image_of_injective _ fun _ _ h => congrArg Blk.pos h

lemma initial_bound (H : Ready W w e)
    (hC : ∀ i, (∫ x, |diffBand O D i x|) ≤ C) (hc : 0 ≤ C)
    (hf : BoundedTest R M f) (n : ℕ) {a : Fin 3 → ℕ} (ha : a ∈ mi 6) (x : E3) :
    |(pa a (physicalShift H O n n f) : E3 → ℝ) x| ≤ C*M + D.massD [] * M := by
  have hb := hf.2.2 a ha
  simp_rw [pa_wd] at hb
  have hu := shift_bound H hC hf.compact n 0 (wd a) hf.2.1 hb x
  have hl : 1 ≤ 2*scalingDimension e := by rw [← O.S.M.delta]; linarith [O.S.delta_bounds.1]
  have hd : 2*scalingDimension e ≤ 3/2 := by rw [← O.S.M.delta]; linarith [O.S.delta_bounds.2]
  have hv := H_bound D hl P.L1.le hd n _ hf.2.1 hb x
  rw [reference_zero,map_sub,Nat.add_zero] at hu
  rw [pa_wd]
  have ht := (mul_le_of_le_one_left hc (Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_pow₀ P.L1.le (n := n)) (show 2*scalingDimension e-3 ≤ 0 by linarith)))
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans
    (hu.trans (mul_le_mul_of_nonneg_right ht hf.2.1)))).trans (add_le_add le_rfl hv)

def initialEnergy (P : Plan N) (r : ℕ) (B : ℝ) :=
  ((box 0 r).card:ℝ) * (P.κ * ((mi 6).card * B^2))

lemma initial_energy (H : Ready W w e) (O : Orbit P e)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
    (ha : anchor n r ⊆ act (boxes P.L j) n)
    {B : ℝ} (hb : ∀ a ∈ mi 6, ∀ x, |(pa a (physicalShift H O n n f) : E3 → ℝ) x| ≤ B)
    (X : Finset Blk) (hx : X ⊆ tl P.L (boxes P.L j) n) :
    ∑ x ∈ X, O.fldO.Q x (insertionShift H O n n f) ≤ initialEnergy P r B := by
  let u := insertionShift H O n n f
  have hh : InBall R f := (lip_of_test hf).1
  have hz (x) (h : x ∈ X) (hne : O.fldO.Q x u ≠ 0) : x ∈ anchor n r := by
    by_contra hn
    have hp := shift_local H O n hf.compact hh hr ha x (hx h) hn
    exact hne ((O.fldO.Q_loc x u 0 (by rw [sub_zero]; exact hp)).trans (O.Q0 x))
  rw [← sum_filter_of_ne hz]
  refine (sum_le_sum_of_subset_of_nonneg
    (show X.filter (· ∈ anchor n r) ⊆ anchor n r from fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ => O.fldO.Q_nonneg _ _)).trans ?_
  rw [initialEnergy,← anchor_size n r,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  change P.κ * (∑ a ∈ (mi 6).filter (· ≠ 0),
    qI x (pa a ∘ₗ lv (H.volumeData O).P P.L x.lev) u) ≤ _
  refine mul_le_mul_of_nonneg_left ?_ P.κp.le
  refine le_trans (b := ∑ _a ∈ (mi 6).filter (· ≠ 0), B^2) ?_ ?_
  · refine sum_le_sum fun a ha => ?_
    rw [(mem_anchor.mp hx).1,qI,LinearMap.comp_apply,show u = insertionShift H O n n f from rfl,
      lv_shift]
    have hi : IntegrableOn (fun _ => B^2) (cb x) := integrableOn_const (by simp [cb_vol])
    refine (integral_mono (sq_int x _) hi fun y =>
      sq_le_sq.mpr ((hb a (mem_filter.mp ha).1 y).trans (le_abs_self _))).trans_eq ?_
    simp [Measure.real]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (sq_nonneg _)

theorem first_uniform (H : Ready W w e) (hj : ReferenceShell O D J)
    (hd : O.S.D.g = D.bump) (hr : R+2 ≤ (r:ℝ)) (M : ℝ) :
    ∃ B, ∀ n ≥ 1, ∀ j, anchor n r ⊆ act (boxes P.L j) n →
      ∀ f, BoundedTest R M f → ∃ ω, Bulk.InsF (twice O.fldO)
        (boxes P.L j) ⟨0,0⟩ w.M₁ n (first H O n j r f) ω B := by
  obtain ⟨C,hC,hc⟩ := bands_integral hj hd
  let v := H.volumeData O
  let K := initialEnergy P r (C*M + D.massD [] * M)
  refine ⟨Real.exp (2*K) * unitPrice v (box 0 r).card,fun n hn j ha f hf => ?_⟩
  have hb (a) (ha : a ∈ mi 6) := initial_bound H (D := D) (O := O) (fun i => (hc i).2) hC hf n ha
  have hu := shifted_ins v (boxes_levels P.odd P.L180 j) H.insert.β_nonneg hn ha
    (anchor_poly P n r).1 ⟨0,0⟩ (initial_energy H O hf hr ha hb)
  rw [anchor_size] at hu
  exact hu

end
end ConformalPhi4.Flow.FC.UV.Marked
