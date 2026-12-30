import ConformalPhi4.UV.Marked.LocalGas

open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Coupling
open scoped ENNReal
set_option Elab.async false
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {D : DCutoff} {A : D.Dynamics P e} {g μ : ℝ} {J : O.S.rg.Shell}
  {X : Finset Blk} {f : Test} {R M : ℝ}
variable {n j r s d : ℕ} {u v : ℕ → Sm}
open BMS.Layers Polymer Extraction Ins
variable {B Y : Finset Blk}
open Fld ActBound
attribute [local irreducible] Dg

def innerTerm (H : Ready W w e) (O : Orbit P e) (f : Test) (r n j : ℕ) (X : Finset Blk) :=
  first H O n j r f X 0 * holeAt O n j (tiles P.L j n) X

def innerFactor (H : Ready W w e) (O : Orbit P e) (f : Test) (n j : ℕ) :=
  let Z := O.bulk.ZZ (boxes P.L j) O.bulk.V n
  Z (insertionShift H O n n f) / Z 0

def innerSum (H : Ready W w e) (O : Orbit P e) (f : Test) (r s n j : ℕ) :=
  ∑ X ∈ (blocks s).powerset, markedUnit H O f r n X * liftedHole O n j X

lemma inner_contains (hn : first H O n j r f X 0 ≠ 0) : anchor n r ⊆ X := by
  by_contra he
  unfold first shiftedUnit at hn
  exact hn (Bulk.unitF_sub he _)

lemma inner_expansion (H : Ready W w e) (O : Orbit P e)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (ha : anchor n r ⊆ act (boxes P.L j) n) :
    innerFactor H O f n j = ∑ X ∈ (tiles P.L j n).powerset, innerTerm H O f r n j X := by
  obtain ⟨h₀,hy⟩ := origin_in P.odd P.L180 ha
  have hh := boxes_levels P.odd P.L180 j
  have hu : O.bulk.ZZ (boxes P.L j) O.bulk.V n (insertionShift H O n n f) =
      O.bulk.InsZ (boxes P.L j) O.bulk.V ⟨0,0⟩ n (first H O n j r f) 0 := by
    have h := unit_identity (H.volumeData O) hh h₀ (fun _ hx => mem_tl.mpr (Or.inr (ha hx))) hy
      (shift_local H O n hf.compact (lip_of_test hf).1 hr ha) 0
    rw [add_zero] at h
    exact h
  dsimp only [innerFactor]
  rw [hu,Bulk.InsZ_eq hh h₀,Finset.sum_div]
  refine Eq.trans (sum_congr (rfl : _ = _) (g := innerTerm H O f r n j) ?_) (sum_subset ?_ ?_)
  · intro X _
    rw [innerTerm,holeAt,Volume.endRatio,Volume.outside_empty,← mul_div_assoc]
    simp only [Bulk.ZZ,Bulk.Vv,ite_self,Volume.outsideGas,pot,tiles]
    rfl
  · exact fun _ h => mem_powerset.mpr (mem_polys.mp (mem_filter.mp h).1).1
  intro X hx hn
  unfold innerTerm
  refine mul_eq_zero_of_left (by_contra fun he => hn ?_) _
  have hz := inner_contains he hy
  exact mem_filter.mpr ⟨mem_polys.mpr ⟨mem_powerset.mp hx,⟨_,hz⟩⟩,hz⟩

lemma inner_window (H : Ready W w e) (O : Orbit P e) (f : Test) (r : ℕ)
    (hb : Bk (boxes P.L j) n (anchor n s)) :
    innerSum H O f r s n j = ∑ X ∈ (anchor n s).powerset, innerTerm H O f r n j X := by
  rw [innerSum,← lift_window,liftX,powerset_image,sum_image (injX n).injOn]
  exact sum_congr rfl fun X hx => congrArg (· * liftedHole O n j X)
    (in_unit H O hb (mem_powerset.mp hx) f r).symm

lemma weight_lower (H : Ready W w e) (j n : ℕ) (X : Finset Blk) :
    2^X.card * holeMax P.L X.card ≤ gw (γl (boxes P.L j) w.M₁ n) X := by
  have h : 4 ≤ w.ratio := by
    linarith only [one_le_Dg (L := P.L),H.terminal.ρ_ge]
  rw [holeMax,← mul_pow,← prod_const,gw]
  refine prod_le_prod (fun _ _ => by positivity) fun x _ => ?_
  have h₀ : 2 * (2 ^ (2*Dg P.L) * 2 : ℝ) ≤ w.M₁ := by
    rw [show 2 * (2 ^ (2*Dg P.L) * 2 : ℝ) = 4 * 2 ^ (2*Dg P.L) by ring]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
      ((le_mul_of_one_le_right (by positivity) H.terminal.C₁_ge).trans H.terminal.M₁_ge)
  unfold γl
  split
  · exact h₀.trans (le_self_pow₀ H.terminal.M1 (by decide))
  exact h₀

lemma inner_tail_aux {ω : Finset Blk → ℝ} {b : ℝ}
    (hw : Bulk.InsF (twice O.fldO) (boxes P.L j) ⟨0,0⟩ w.M₁ n (first H O n j r f) ω b)
    (ha : anchor n r ⊆ act (boxes P.L j) n) (hb : anchor n s ⊆ act (boxes P.L j) n)
    (hs : r+2*d ≤ s) :
    |∑ X ∈ (tiles P.L j n).powerset \ (anchor n s).powerset, innerTerm H O f r n j X| ≤
      (1/2:ℝ)^d * b := by
  let y := yv P.L (boxes P.L j) ⟨0,0⟩ n
  have hy : y ∈ anchor n r := (origin_in P.odd P.L180 ha).2
  let S := (tiles P.L j n).powerset \ (anchor n s).powerset
  let U := S.filter fun X => y ∈ X
  let c := fun X => gw (γl (boxes P.L j) w.M₁ n) X * ω X
  have hn (X) : 0 ≤ c X :=
    mul_nonneg (gw_nonneg (one_le_γl H.terminal.M1 _) _) (hw.num.nonneg _)
  have hsum : ∑ X ∈ U, c X ≤ b :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sdiff_subset)
      (fun _ _ _ => hn _)).trans hw.num.sum
  have he : ∑ X ∈ S, innerTerm H O f r n j X = ∑ X ∈ U, innerTerm H O f r n j X := by
    symm
    exact sum_filter_of_ne fun X _ h => inner_contains (left_ne_zero_of_mul h) hy
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ (1/2:ℝ)^d)))
  rw [mul_sum]
  refine sum_le_sum fun X hx => ?_
  obtain ⟨hm,hx⟩ := mem_filter.mp hx
  obtain ⟨ht,hu⟩ := mem_sdiff.mp hm
  have ht' := mem_powerset.mp ht
  by_cases hc : Conn (Tch P.L) X
  swap
  · rw [innerTerm,hw.conn X hc,Pi.zero_apply,zero_mul,abs_zero]
    exact mul_nonneg (by positivity) (hn _)
  have hd : d ≤ X.card := by
    by_contra! hd
    exact hu (mem_powerset.mpr (near_anchor (boxes_levels P.odd P.L180 j) hb ht' hc hx hy (by omega)))
  have hv := (hw.bd X (mem_polys.mpr ⟨ht',hc.1⟩) hx).val 0
  simp only [Fld.G,twice,O.Q0,add_zero,Real.exp_zero,prod_const_one,mul_one] at hv
  obtain ⟨hp,_,hq⟩ := hole_form H O (j := j) (n := n) subset_rfl ht'
  rw [innerTerm,abs_mul,abs_of_pos hp,mul_comm]
  have hm' := mul_le_mul_of_nonneg_right (weight_lower H j n X) (hw.num.nonneg X)
  rw [mul_assoc] at hm'
  exact (mul_le_mul hq hv (abs_nonneg _) (hp.le.trans hq)).trans (by
    calc
      _ = (1/2:ℝ)^X.card * (2^X.card * (holeMax P.L X.card * ω X)) := by
        rw [← mul_assoc,← mul_pow,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow,one_mul]
      _ ≤ (1/2:ℝ)^X.card * c X := mul_le_mul_of_nonneg_left hm' (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) (hn _))

theorem inner_tail (H : Ready W w e) (hj : ReferenceShell O D J) (hg : O.S.D.g = D.bump)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) :
    ∃ b : ℝ, ∀ d : ℕ, ∀ᶠ p in depths,
      |innerFactor H O f p.1 p.2 - innerSum H O f r (r+2*d) p.1 p.2| ≤ (1/2:ℝ)^d * b := by
  obtain ⟨b,hb⟩ := first_uniform H hj hg hr M
  refine ⟨b,fun d => ?_⟩
  rw [depths,eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 1] with n hn
  filter_upwards [anchor_bulk P.L180 n (r+2*d),anchor_active P.L180 n r] with j hu ha
  obtain ⟨ω,hw⟩ := hb n hn j ha f hf
  have ht : anchor n (r+2*d) ⊆ tiles P.L j n := fun _ hz => mem_tl.mpr (Or.inr (hu.sub hz))
  change |innerFactor H O f n j - innerSum H O f r (r+2*d) n j| ≤ _
  rw [inner_expansion H O hf hr ha,inner_window H O f r hu,
    ← sum_sdiff_eq_sub (powerset_mono.mpr ht)]
  exact inner_tail_aux hw ha hu.sub le_rfl

end
end ConformalPhi4.Flow.FC.UV.Marked
