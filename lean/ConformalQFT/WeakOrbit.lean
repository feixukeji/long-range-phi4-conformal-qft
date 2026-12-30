import ConformalQFT.MovingTuning
import ConformalQFT.WeakJetNorm
import ConformalPhi4.UV.Nine

/-! A common limit at all integer offsets. Compactness is taken in
scalar evaluations of jets, not in a norm on a ball of fields. -/
namespace ConformalQFT.Lattice.Moving
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 5800
set_option Elab.async false

/-- The three coordinates whose limits are obtained by compactness.
The ordered-pair kernels have a separate explicit pointwise limit. -/
structure Bulk where
  g : ℂ
  m : ℂ
  R : Rem

def Bulk.InRange (v : Bulk) (s : Stage) :=
  v.g.im = 0 ∧ v.m.im = 0 ∧
  ‖v.g - (s.x:ℂ)‖ ≤ 1/4*s.q ∧ ‖v.m‖ ≤ 1/4*s.m ∧
  RemainderClass s.L 0 s.h s.κ s.t v.R ∧
  globalFieldNorm s.L 0 0 s.h s.κ v.R ≤ ENNReal.ofReal (1/4*s.f) ∧
  globalZeroNorm s.L 0 0 s.t v.R ≤ ENNReal.ofReal (1/4*s.z)

def Approaches {ι : Type} (l : Filter ι) (u : ι → State) (v : Bulk) :=
  Tendsto (fun i => (u i).g) l (𝓝 v.g) ∧ Tendsto (fun i => (u i).m) l (𝓝 v.m) ∧
  ∀ X, WeakJet.Vary l (fun i => (u i).R X) (v.R X)

namespace System

variable {ι : Type} {U : Ultrafilter ι} {w : System} {N g m : ℝ} {k : ι → ℕ}

private lemma real_limit {a : ι → ℂ} {x : ℂ}
    (h : Tendsto a (U : Filter ι) (𝓝 x)) (ha : ∀ᶠ i in (U : Filter ι), (a i).im = 0) :
    x.im = 0 :=
  tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp h)
    (tendsto_const_nhds.congr' (ha.mono fun _ hi => hi.symm))

private lemma coordinate {a : ι → ℂ} {x : ℂ} {C : ℝ}
    (h : ∀ᶠ i in (U : Filter ι), ‖a i-x‖ ≤ C) :
    ∃ b : ℂ, Tendsto a (U : Filter ι) (𝓝 b) ∧ ‖b-x‖ ≤ C := by
  obtain ⟨b,ht⟩ := WeakJet.scalar_limit U (f := a) (C := C+‖x‖)
    (h.mono fun i hi => (norm_le_norm_sub_add _ _).trans (add_le_add hi le_rfl))
  exact ⟨b,ht,le_of_tendsto (ht.sub_const x).norm h⟩

theorem compact_orbit (H : w.CriticalOrbit N g m) (hε : 0 < w.ε)
    (hh : 1 ≤ (w.late 0).h) (hk : 0 ≤ w.κ) (ht : Tendsto k (U : Filter ι) atTop) :
    ∃ v : Bulk, v.InRange (w.late 0) ∧
      Approaches (U : Filter ι) (fun i => w.run g m (k i)) v := by
  let s := w.late 0
  let u := fun i => w.run g m (k i)
  let l := (U : Filter ι)
  have hs : ∀ᶠ i in l, (w.late (k i)).Ball (1/4) (u i) := ht.eventually H.2.2.2
  have hr (i) : (u i).IsReal w.L 0 := (H.1 (k i)).1
  have he : 0 < s.e := hε
  obtain ⟨a,ha,ha'⟩ := coordinate (U := U) (x := (s.x:ℂ)) (a := fun i => (u i).g)
    (C := 1/4*s.q) (hs.mono fun _ h => h.2.1)
  obtain ⟨b,hb,hb'⟩ := coordinate (U := U) (x := 0) (a := fun i => (u i).m)
    (C := 1/4*s.m) (hs.mono fun _ h => by rw [sub_zero]; exact h.2.2.1)
  rw [sub_zero] at hb'
  have hc : 0 ≤ 1/4*s.f := mul_nonneg (by norm_num) (Stage.f_pos he).le
  have hpoly (X : Finset Blk) : ∀ᶠ i in l, WeakJet.Bounded s.h s.κ (1/4*s.f) ((u i).R X) := by
    filter_upwards [hs] with i hi
    by_cases hx : IsPoly w.L 0 X
    · exact ⟨hi.1.2.2.2 X hx,(le_polymerNorm w.odd.pos le_rfl hx _).trans hi.2.2.2.1⟩
    · rw [funext (hi.1.2.1 X hx)]
      exact ⟨BMS.Order.StepReg.Reg.const _,by simp [BMS.Order.fieldNorm,QEstimate.jet_zero]⟩
  choose A hA using fun X => WeakJet.activity U hh hk hc (hpoly X)
  let R : Rem := fun X => (A X).toFun
  have hv (X) : WeakJet.Vary l (fun i => (u i).R X) (R X) :=
    (hA X).vary hh hk hc (hpoly X)
  have hval (X) (φ) : Tendsto (fun i => (u i).R X φ) l (𝓝 (R X φ)) :=
    (hv X).value tendsto_id tendsto_const_nhds
  have hsupp : SupportedOnPolymers w.L 0 R := by
    intro X hx φ
    exact tendsto_nhds_unique (hval X φ) (tendsto_const_nhds.congr'
      (hs.mono fun i hi => (hi.1.2.1 X hx φ).symm))
  have hsym : RemainderSymmetry w.L 0 R := by
    constructor
    · intro X hx φ
      exact tendsto_nhds_unique (hval _ _) ((hval _ _).congr'
        (hs.mono fun i hi => (hi.1.2.2.1.even X hx φ).symm))
    · intro X hx y φ ψ hψ
      exact tendsto_nhds_unique (hval _ _) ((hval _ _).congr'
        (hs.mono fun i hi => (hi.1.2.2.1.translation X hx y φ ψ hψ).symm))
    · intro X hx y φ ψ hψ
      exact tendsto_nhds_unique (hval _ _) ((hval _ _).congr'
        (hs.mono fun i hi => (hi.1.2.2.1.reflection X hx y φ ψ hψ).symm))
  obtain ⟨hF,hZ⟩ := WeakJet.global_norms (U := U) (R := fun i => (u i).R) (r := R)
    (L := w.L) (fun X _ => hA X) s.h s.t s.κ
  have hf := hF.bound (b := ENNReal.ofReal (1/4*s.f)) (hs.mono fun _ h => h.2.2.2.1)
  have hz := hZ.bound (b := ENNReal.ofReal (1/4*s.z)) (hs.mono fun _ h => h.2.2.2.2)
  refine ⟨⟨a,b,R⟩,⟨real_limit ha (Eventually.of_forall fun i => (hr i).1),
    real_limit hb (Eventually.of_forall fun i => (hr i).2.1),ha',hb',
    ⟨hsupp,hsym,fun X _ => ⟨BMS.Order.nine (A X),rfl⟩,?_,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz⟩,
      hf,hz⟩,ha,hb,hv⟩
  intro X φ
  by_cases hx : IsPoly w.L 0 X
  · exact real_limit (U := U) (hval X φ) (Eventually.of_forall fun i => (hr i).2.2.2 X hx φ)
  · change (R X φ).im = 0
    rw [hsupp X hx]; rfl

def offset (n : ℕ) (i : ℤ) := ((n:ℤ)+i).toNat

lemma offset_top (i : ℤ) : Tendsto (fun n => offset n i) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (m+i.natAbs)] with n hn
  unfold offset
  omega

lemma offset_succ (i : ℤ) : ∀ᶠ n in atTop, offset n (i+1) = offset n i + 1 := by
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  unfold offset
  omega

theorem offsets (H : w.CriticalOrbit N g m) (hε : 0 < w.ε)
    (hh : 1 ≤ (w.late 0).h) (hk : 0 ≤ w.κ) (ht : Tendsto k (U : Filter ι) atTop) :
    ∃ v : ℤ → Bulk, ∀ j, (v j).InRange (w.late 0) ∧
      Approaches (U : Filter ι) (fun i => w.run g m (offset (k i) j)) (v j) := by
  choose v hv using fun j => compact_orbit H hε hh hk ((offset_top j).comp ht)
  exact ⟨v,hv⟩

end System
end
end ConformalQFT.Lattice.Moving
