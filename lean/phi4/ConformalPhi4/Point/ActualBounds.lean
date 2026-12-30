import ConformalPhi4.Point.Startup

/-! 对真实裸场矩应用多标记定理。移动量小时，先在起始分割中
相减；移动量较大而待移动点孤立时，在两条同步推进的轨道中相减。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}
variable {n : ℕ} {x z : Fin n → R3} {e f : Finset (Fin n)} {i j : Fin n}
  {ν : Limit.Law} (d : Limit.PointCase F U ν)

open FSp EndPoint Polymer Extraction Dynamics.Frame
variable {hn : 2 ≤ n} {k : ℕ} {K : ℝ}
local notation "Δ" => scalingDimension ε

def localChange (A : D.Dynamics P ε) (g m : ℝ) (x z : Fin n → R3) (i : Fin n)
    (e : Finset (Fin n)) :=
  if i ∈ e then blendSeq (material A g m x e) (material A g m z e) (-1)
  else material A g m x e

omit [NeZero P.L] in
lemma Shift.off (h : Shift hn x z i) (he : i ∉ e) (A : D.Dynamics P ε) (g m : ℝ) :
    material A g m x e = material A g m z e :=
  material_same _ _ _ (fun _ hj => (h.same _ (fun he' => he (he' ▸ hj))).symm)

variable (hs : Shift hn x z i) (hu : 0 < ‖z i‖)
include d hs hu in
theorem local_read (hl : ‖z i‖ < 1/4) (k : ℕ) :
    readMany A g m 0 (k+k) (groupsAt P x) (localChange A g m x z i) =
      ((bareKernel d.data k x:ℂ) - bareKernel d.data k z) := by
  have ht : groupsAt P x = groupsAt P z := by rw [groupsAt,groupsAt,hs.small_tiles P hl]
  rw [← read_bare d x,← read_bare d z,← ht]
  obtain ⟨e,he,hi⟩ := group_has P x i
  obtain ⟨w,_,hw,_⟩ := initial_diff d he hs hi hu hl
  have hv := w.before.admitted
  rw [hw] at hv
  let s := (groupsAt P x).erase e
  have h (f) (hf : f ∈ s) : Admitted A (material A g m x f) :=
    initial_admit d (mem_erase.mp hf).2
  have hez : e ∈ groupsAt P z := ht ▸ he
  have hb := pinned_blend d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical h 0 (k+k)
    (notMem_erase e _) (initial_admit d he) (initial_admit d hez) hv
  rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,← sub_eq_add_neg,pinned_self,
    show insert e s = _ from insert_erase he] at hb
  have hf (f) (hf : f ∈ groupsAt P x) (hne : f ≠ e) :=
    disjoint_groups he hf (Ne.symm hne) hi
  rw [read_at _ _ _ _ _ he (u := localChange A g m x z i) (v := material A g m x)
    (fun f ht hn => if_neg (hf f ht hn)),
    read_at _ _ _ _ _ he (u := material A g m z) (v := material A g m x)
      (fun f ht hn => (hs.off (hf f ht hn) A g m).symm)]
  rw [localChange,if_pos hi]
  exact hb

namespace Paths
variable (V : Paths F K) {L : ℝ} (hL : 0 < L) (h : PriceBound A g m n L)
local notation "B₀" => unitPriceAt A C K n
include V d hL h

theorem basic_bound (hn : 2 ≤ n) (hx : x ∈ Conf (Fin n) R3) (k : ℕ) :
    |bareKernel d.data k x| ≤ densityBound hn Δ (L * B₀^n) x := by
  let i : Fin n := ⟨0,by omega⟩
  have ht (e) (he : e ∈ groupsAt P x) := V.ordinary d (k+k) hn hx (spaced_self hn x) he
  have hh := launch_all (l := k+k) (z := x) (flip := False) (hn := hn) (i := i)
    (f₀ := fun _ => material A g m x) hL h hx (unitPriceAt_one A C K n) zero_le_one
    (by intro e he; simpa only [ite_self,mul_one,false_and] using ht e he)
  simpa only [readPair,if_false,read_bare d,Complex.norm_real,Real.norm_eq_abs,mul_one] using hh

include hs hu in
theorem local_bound (hl : ‖z i‖ < 1/4) (k : ℕ) :
    |bareKernel d.data k x - bareKernel d.data k z| ≤
      densityBound hn Δ (L * B₀^n) x * (‖z i‖ / neighborDistance hn x i)^gainPower := by
  have ha := Real.rpow_pos_of_pos (div_pos hu (near_pos hn hs.conf i)) gainPower
  have hh := launch_all (l := k+k) (z := z) (flip := False) (hn := hn) (i := i)
    (f₀ := fun _ => localChange A g m x z i) hL h hs.conf (unitPriceAt_one A C K n) ha.le
  have he : ‖readPair False (fun _ => readMany A g m 0 (k+k) (groupsAt P x)
      (localChange A g m x z i))‖ = |bareKernel d.data k x - bareKernel d.data k z| := by
    rw [readPair,if_false,local_read d hs hu hl,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [← he]
  apply hh
  intro e he
  by_cases hi : i ∈ e
  · simpa only [localChange,if_pos hi,false_and] using V.tiny d hs hu (k+k) hl he hi
  simpa only [localChange,if_neg hi,mul_one,false_and] using V.ordinary d (k+k) hn hs.conf hs.spaced he

include hs hu in
theorem remote_bound (hl : 1/4 ≤ ‖z i‖) (hr : diameterCap n < neighborDistance hn x i) (k : ℕ) :
    |bareKernel d.data k x - bareKernel d.data k z| ≤
      densityBound hn Δ (L * B₀^n) x * (‖z i‖ / neighborDistance hn x i)^gainPower := by
  have ha := Real.rpow_pos_of_pos (div_pos hu (near_pos hn hs.conf i)) gainPower
  have ht := hs.groups_eq P ((diameter_big _).trans_lt hr)
  let b := fun (c : Bool) (e : Finset (Fin n)) =>
    if c then material A g m x e else material A g m z e
  have he : ‖readPair True (fun c => readMany A g m 0 (k+k) (groupsAt P x) (b c))‖ =
      |bareKernel d.data k x - bareKernel d.data k z| := by
    have he₁ : b true = material A g m x := rfl
    have he₂ : b false = material A g m z := rfl
    rw [readPair,if_pos trivial,he₁,he₂,read_bare d x,ht,read_bare d z,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [← he]
  refine launch_all (z := z) (i := i) hL h hs.conf (unitPriceAt_one A C K n) ha.le ?_
  intro e he
  by_cases hi : i ∈ e
  · have h₁ : ¬1 < e.card := fun h => hr.not_ge (cluster_near hn he h hi)
    have := one_piece h₁ hi
    subst e
    simpa only [b,mem_singleton_self,if_true,true_and] using V.large d hs hu (k+k) hl
  simpa only [b,if_false,mul_one,hi,true_and,← hs.off hi A g m,ite_self] using
    V.ordinary d (k+k) hn hs.conf hs.spaced he

end Paths
end
end ConformalPhi4.Point
