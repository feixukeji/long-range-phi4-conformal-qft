import ConformalPhi4.UV.Marked.LocalUnit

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
open GasLog
attribute [local irreducible] Dg

def innerGas (O : Orbit P e) (s n : ℕ) :=
  Volume.outsideGas (Tch P.L) (blocks s) (fun x => O.fineV n x 0) (fun Y => O.kReal n Y 0)

def otherGas (A : D.Dynamics P e) (g μ : ℝ) (s n : ℕ) :=
  Volume.outsideGas (Tch P.L) (blocks s) (fun _ => Volume.zeroV A g μ n) (Volume.plainK A g μ n)

lemma Pair.gases (h : Pair O A g μ) (s : ℕ) (X : Finset Blk) :
    Same (fun n => innerGas O s n X) (fun n => otherGas A g μ s n X) := by
  have hv (x : Blk) (n : ℕ) : refV A g μ n x 0 = Volume.zeroV A g μ n := by
    change (∫ _y in cb x, Volume.zeroV A g μ n) = _
    simp [Measure.real]
  have hk (Y : Finset Blk) (n : ℕ) : refK A g μ n Y 0 = Volume.plainK A g μ n Y := by
    rw [refK,Volume.evalData,map_zero]; rfl
  unfold innerGas otherGas Volume.outsideGas gOut
  refine Same.sum _ fun C _ => Same.comp (f := fun p : ℝ × ℝ => p.1 * p.2)
    (Same.pair (Same.prod _ fun x hx => ?_) (Same.prod _ fun Y _ => ?_)) (by fun_prop)
  · have he := h.readV Samples.zero (blocks_layer s x (mem_sdiff.mp hx).1)
    simp only [hv] at he
    exact he.comp (f := fun z => Real.exp (-z)) (by fun_prop)
  have he := h.readK Samples.zero Y
  simp only [hk] at he
  exact he

lemma other_empty (hc : A.Critical g μ) (room : Volume.TerminalRoom A) (s n : ℕ) :
    (2^((blocks s).card):ℝ)⁻¹ ≤ otherGas A g μ s n ∅ := by
  have he := Volume.endGas_plain room hc n (blocks_layer s)
  have hb := (he.single subset_rfl (mul_nonneg P.coeff_pos.le A.S.small.range.1.le)).2.1
  have hn : nbr (Tch P.L) (blocks s) (blocks s) = blocks s := by
    exact Subset.antisymm (filter_subset _ _) fun x hx =>
      mem_filter.mpr ⟨hx,x,hx,tch_refl P.odd.pos x⟩
  rw [Volume.endRatio,Volume.outside_eq he.hyp.refl subset_rfl,hn,sdiff_self,show (⊥:Finset Blk) = ∅ by rfl,sum_empty,
    neg_zero,Real.exp_zero,Xi_empty,one_mul,div_le_iff₀ (he.formula subset_rfl).1] at hb
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  rw [mul_comm]; exact hb

def innerRatio (O : Orbit P e) (s n : ℕ) (X : Finset Blk) :=
  innerGas O s n X / innerGas O s n ∅

lemma Pair.ratios (h : Pair O A g μ) (room : Volume.TerminalRoom A) (s : ℕ) (X : Finset Blk) :
    Same (fun n => innerRatio O s n X) (fun n => Volume.plainRatio A g μ n (blocks s) X) := by
  obtain ⟨z,hz,hz'⟩ := h.gases s X
  obtain ⟨b,hb,hb'⟩ := h.gases s ∅
  have hp : 0 < b := lt_of_lt_of_le (by positivity)
    (ge_of_tendsto hb' (Eventually.of_forall (other_empty h.crit room s)))
  exact ⟨_,hz.div hb hp.ne',hz'.div hb' hp.ne'⟩

lemma ratio_local (H : Ready W w e) (O : Orbit P e)
    (hb : Bk (boxes P.L j) n (anchor n s)) (hx : X ⊆ blocks s) :
    holeAt O n j (anchor n s) (liftX n X) = innerRatio O s n X := by
  rw [holeAt,← lift_window]
  change _ = Volume.endRatio (Tch P.L) (blocks s) (fun x => O.fineV n x 0) (fun Y => O.kReal n Y 0) X
  refine Volume.ratio_image_field (inj n) (fun x _ y _ => touch P.odd.pos n x y) hx ?_ ?_
  · intro x hh
    change O.V (liftB n x) 0 = _
    rw [O.V_lift n (blocks_layer s x hh),Orbit.scale,map_zero]
  intro Y hy
  rw [weights,local_K H O hb hy,Orbit.scale,map_zero]

lemma Same.gap {x y : ℕ → ℝ} (h : Same x y) :
    Tendsto (fun n => x n-y n) atTop (𝓝 0) := by
  obtain ⟨b,h₁,h₂⟩ := h
  simpa using h₁.sub h₂

def liftedHole (O : Orbit P e) (n j : ℕ) (X : Finset Blk) :=
  holeAt O n j (tiles P.L j n) (liftX n X)

lemma Pair.holes (h : Pair O A g μ) (H : Ready W w e) (room : Volume.TerminalRoom A)
    (hx : Layer X) :
    Tendsto (fun p => liftedHole O p.1 p.2 X - Volume.rInfinite A g μ p.1 X) depths (𝓝 0) := by
  obtain ⟨r,hr⟩ := (Volume.window_eventually hx).exists
  let C := (6*e^(1/8:ℝ)) * ((2*Dg P.L*X.card:ℝ) * (5/w.ratio*Real.exp 1)) * holeMax P.L X.card
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5)
    (by norm_num)).mul_const C
  rw [zero_mul] at ht
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have he : 0 < δ/3 := by positivity
  obtain ⟨d,h₁,h₂⟩ := ((ht.eventually_lt_const he).and
    ((Volume.boundary_vanish P e X).eventually_lt_const he)).exists
  let s := r+2*d+1
  have hs : X ⊆ blocks s := hr.trans (Volume.window_mono (show r ≤ s by unfold s; omega))
  rw [depths,eventually_curry_iff]
  filter_upwards [Metric.tendsto_nhds.mp (h.ratios room s X).gap _ he] with n hn
  filter_upwards [anchor_bulk P.L180 n s] with j hj
  have hu := mixed_bound H O (lifted n (show X ⊆ blocks r from hr)) hj.sub (d := d) le_rfl
  dsimp only at hu
  rw [ratio_local H O hj hs,show (liftX n X).card = X.card from card_image_of_injective _ (inj n)] at hu
  have hv := (Volume.infinite_compare room h.crit n hr (d := d) (s := s) (by unfold s; omega)).trans_lt h₂
  rw [Real.dist_eq,sub_zero] at hn ⊢
  change |holeAt O n j (tiles P.L j n) (liftX n X) - Volume.rInfinite A g μ n X| < _
  rw [abs_sub_comm] at hv
  refine (abs_sub_le _ _ _).trans_lt ((add_le_add hu ((abs_sub_le _ _ _).trans
    (add_le_add hn.le hv.le))).trans_lt ?_)
  change (4/5:ℝ)^d*C + (δ/3 + δ/3) < δ
  linarith only [h₁]

end
end ConformalPhi4.Flow.FC.UV.Marked
