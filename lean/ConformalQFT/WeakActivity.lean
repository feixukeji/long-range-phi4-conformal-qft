import ConformalQFT.WeakJet
import ConformalPhi4.UV.Coupling.Ten
import ConformalPhi4.BMS.Regularity

/-! Compactness of a ten-derivative ball on a fixed polymer, tested
through degree nine on converging backgrounds and directions. The
stronger seminorm on the limiting derivatives is continuous as well. -/
namespace ConformalQFT.Lattice.WeakJet
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open UV.Coupling
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false

variable {ι : Type} {X : Finset Blk} {j : ℕ} {h κ C : ℝ}
local notation "V" => BMS.Field 6 (show 2 ≤ 6 by decide) X
local notation "q" => directionNorm 6 (show 2 ≤ 6 by decide) X
variable {F : ι → BMS.Field 6 (by decide) X → ℂ}

def Converges (l : Filter ι) (F : ι → V → ℂ) (f : V → ℂ) :=
  ∀ j ≤ 9, ∀ (x : V) (v : Fin j → V),
    Tendsto (fun i => iteratedFDeriv ℝ j (F i) x v) l (𝓝 (iteratedFDeriv ℝ j f x v))

def Bounded (h κ C : ℝ) (f : V → ℂ) :=
  BMS.Order.StepReg.Reg 10 f ∧ BMS.Order.fieldNorm 10 h κ f ≤ ENNReal.ofReal C

private lemma modulus (hh : 1 ≤ h) (hk : 0 ≤ κ) (hc : 0 ≤ C) (hj : j ≤ 9) (x : V) :
    ∃ D > (0:ℝ), (∀ v : V, q v ≤ D * ‖v‖) ∧
      ∃ M : V → ℝ, (∀ y, 0 ≤ M y) ∧ Tendsto M (𝓝 x) (𝓝 0) ∧
      ∀ f : V → ℂ, Bounded h κ C f → ∀ y,
        sharp q (iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j f x) ≤ ENNReal.ofReal (M y) := by
  obtain ⟨D,hD,hq⟩ := trace_bound_uniform (X := X) (hσ := (by decide : 2 ≤ 6)) (by decide)
  let M (y : V) := D*‖y-x‖ * mixedPrice h C j * (largeReg κ x + largeReg κ y)
  have hh' := zero_lt_one.trans_le hh
  have hp : 0 ≤ mixedPrice h C j := by unfold mixedPrice endPrice jetPrice; positivity
  refine ⟨D+1,by positivity,fun v => (hq v).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),M,?_,?_,?_⟩
  · intro y
    unfold M largeReg
    positivity
  · have hreg : Continuous (fun y : V => largeReg κ y) :=
      (GaussianSquare.grad_continuous.const_mul κ).rexp
    have hM : Continuous M := by unfold M; fun_prop
    simpa only [M,sub_self,norm_zero,mul_zero,zero_mul] using hM.tendsto x
  · rintro f ⟨⟨A,rfl⟩,hb⟩ y
    refine iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
    refine (full_diff A hh' hk hc hb hj x y _ (fun i => (v i).property.trans hh)).trans ?_
    have hreg : 0 ≤ largeReg κ x + largeReg κ y :=
      add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((min_le_right ..).trans (hq _)) hp) hreg

private lemma bound_op (hh : 0 < h) (hc : 0 ≤ C) (hj : j ≤ 9) (x : V) :
    ∃ K : ℝ, ∀ f : V → ℂ, Bounded h κ C f → ‖iteratedFDeriv ℝ j f x‖ ≤ K := by
  obtain ⟨D,hD,hq⟩ := trace_bound_uniform (X := X) (hσ := (by decide : 2 ≤ 6)) (by decide)
  refine ⟨(D+1)^j*((h^j / j.factorial)⁻¹ * (C * largeReg κ x)),?_⟩
  rintro f ⟨⟨A,rfl⟩,hb⟩
  exact opNorm_of_sharp (by positivity : 0 < D+1)
    (fun v => (hq v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (by unfold largeReg; positivity) (sharp_ten A hh hc hb x (by omega))

lemma sharp_le {l : Filter ι} [l.NeBot] {A : ι → V [×j]→L[ℝ] ℂ} {a : V [×j]→L[ℝ] ℂ}
    (ht : ∀ v, Tendsto (fun i => A i v) l (𝓝 (a v))) {b : ℝ≥0∞}
    (hb : ∀ᶠ i in l, sharp q (A i) ≤ b) : sharp q a ≤ b := by
  refine iSup_le fun v => le_of_tendsto
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht (fun i => (v i).val)).norm) ?_
  exact hb.mono fun i hi => (sharp_eval_le _ _ (fun k => (v k).property)).trans hi

private lemma equi (hh : 1 ≤ h) (hk : 0 ≤ κ) (hc : 0 ≤ C) (hj : j ≤ 9) (x : V)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ f : V → ℂ, Bounded h κ C f → ∀ y ∈ Metric.ball x r,
      ‖iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j f x‖ ≤ ε := by
  obtain ⟨D,hD,hq,M,hm,ht,hb⟩ := modulus hh hk hc hj x
  have ht' := ht.const_mul (D^j)
  rw [mul_zero] at ht'
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (ht'.eventually_le_const hε)
  exact ⟨r,hr,fun f hf y hy => (opNorm_of_sharp hD hq (hm y) (hb f hf y)).trans (hr' hy)⟩

def Vary (l : Filter ι) (F : ι → V → ℂ) (f : V → ℂ) :=
  ∀ j ≤ 9, ∀ (x : V) (v : Fin j → V),
    Tendsto (fun p : ι × V × (Fin j → V) => iteratedFDeriv ℝ j (F p.1) p.2.1 p.2.2)
      (l ×ˢ 𝓝 (x,v)) (𝓝 (iteratedFDeriv ℝ j f x v))

lemma Vary.test {l : Filter ι} {f : V → ℂ} (H : Vary l F f)
    {α : Type} {m : Filter α} {k : α → ι} (hu : Tendsto k m l)
    (hj : j ≤ 9) {x : V} {y : α → V} {v : Fin j → V} {w : α → Fin j → V}
    (hy : Tendsto y m (𝓝 x)) (hw : Tendsto w m (𝓝 v)) :
    Tendsto (fun i => iteratedFDeriv ℝ j (F (k i)) (y i) (w i)) m
      (𝓝 (iteratedFDeriv ℝ j f x v)) :=
  (H j hj x v).comp (hu.prodMk (hy.prodMk_nhds hw))

lemma Vary.value {l : Filter ι} {f : V → ℂ} (H : Vary l F f)
    {α : Type} {m : Filter α} {k : α → ι} (hu : Tendsto k m l)
    {x : V} {y : α → V} (hy : Tendsto y m (𝓝 x)) :
    Tendsto (fun i => F (k i) (y i)) m (𝓝 (f x)) := by
  simpa only [iteratedFDeriv_zero_apply] using H.test hu (by decide : 0 ≤ 9) hy
    (tendsto_const_nhds (x := (Fin.elim0 : Fin 0 → V)))

theorem Converges.vary {l : Filter ι} {f : V → ℂ} (H : Converges l F f)
    (hh : 1 ≤ h) (hk : 0 ≤ κ) (hc : 0 ≤ C)
    (hb : ∀ᶠ i in l, Bounded h κ C (F i)) : Vary l F f := by
  intro j hj x v
  obtain ⟨K,hK⟩ := bound_op (κ := κ) (zero_lt_one.trans_le hh) hc hj x
  have hfst : Tendsto (Prod.fst : ι × V × (Fin j → V) → ι) (l ×ˢ 𝓝 (x,v)) l := tendsto_fst
  have hsnd : Tendsto (Prod.snd : ι × V × (Fin j → V) → V × (Fin j → V))
      (l ×ˢ 𝓝 (x,v)) (𝓝 (x,v)) := tendsto_snd
  refine moving_both (J := fun p : ι × V × (Fin j → V) => iteratedFDeriv ℝ j (F p.1))
    (a := iteratedFDeriv ℝ j f x) ((H j hj x v).comp hfst)
    (hfst.eventually (hb.mono fun i hi => hK _ hi)) ?_ hsnd.fst_nhds hsnd.snd_nhds
  intro ε hε
  obtain ⟨r,hr,h⟩ := equi hh hk hc hj x ε hε
  exact ⟨r,hr,hfst.eventually (hb.mono fun i hi => h _ hi)⟩

theorem activity (U : Ultrafilter ι) (hh : 1 ≤ h) (hk : 0 ≤ κ) (hc : 0 ≤ C)
    (hb : ∀ᶠ i in (U : Filter ι), Bounded h κ C (F i)) :
    ∃ A : BMS.Order.Activity 9 6 (by decide) X, Converges (U : Filter ι) F A := by
  have hh' := zero_lt_one.trans_le hh
  have hjet (j) (hj : j ≤ 9) (x : V) :
      ∃ a : V [×j]→L[ℝ] ℂ, ∀ v, Tendsto (fun i => iteratedFDeriv ℝ j (F i) x v)
        (U : Filter ι) (𝓝 (a v)) := by
    obtain ⟨K,hK⟩ := bound_op (κ := κ) hh' hc hj x
    exact compact (A := fun i => iteratedFDeriv ℝ j (F i) x) U (hb.mono fun i hi => hK _ hi)
  choose J hJ using hjet
  let f (x : V) := J 0 (by decide) x Fin.elim0
  have hs (j) (hj : j ≤ 9) (x : V) :
      Tendsto (fun y => sharp q (J j hj y - J j hj x)) (𝓝 x) (𝓝 0) ∧ ContinuousAt (J j hj) x := by
    obtain ⟨D,hD,hq,M,hm,ht,hmod⟩ := modulus hh hk hc hj x
    have h (y) : sharp q (J j hj y - J j hj x) ≤ ENNReal.ofReal (M y) :=
      sharp_le (A := fun i => iteratedFDeriv ℝ j (F i) y - iteratedFDeriv ℝ j (F i) x)
        (l := U) (fun v => (hJ j hj y v).sub (hJ j hj x v)) (hb.mono fun i hi => hmod _ hi y)
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) h,?_⟩
    · simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
    · refine continuity (J j hj) x (M := fun y => D^j * M y)
        (fun y => opNorm_of_sharp hD hq (hm y) (h y)) ?_
      simpa only [mul_zero] using ht.const_mul (D^j)
  have hd (j) (hj : j < 9) (x : V) :
      HasFDerivAt (J j hj.le) ((J (j+1) hj x).curryLeft) x := by
    refine derivative (F := F) (l := U) x (hJ j hj.le) (hJ (j+1) hj x) (hb.mono fun i hi =>
      hi.1.smooth.differentiable_iteratedFDeriv (by exact_mod_cast (show j < 10 by omega))) ?_
    intro ε hε
    obtain ⟨r,hr,h⟩ := equi hh hk hc hj x ε hε
    exact ⟨r,hr,hb.mono fun i hi => h _ hi⟩
  have hid (j) (hj : j ≤ 9) : iteratedFDeriv ℝ j f = J j hj := identify J hd j hj
  have hf : ContDiff ℝ (9 : ℕ) f := by
    rw [contDiff_nat_iff_continuous_differentiable]
    constructor
    · intro j hj
      rw [hid j hj]
      exact continuous_iff_continuousAt.mpr fun x => (hs j hj x).2
    · intro j hj
      rw [hid j hj.le]
      exact fun x => (hd j hj x).differentiableAt
  have hfin (j) (hj : j ≤ 9) (x : V) : sharp q (iteratedFDeriv ℝ j f x) ≠ ⊤ := by
    rw [hid j hj]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r :=
      (h^j / j.factorial)⁻¹ * (C * largeReg κ x))) (sharp_le
      (A := fun i => iteratedFDeriv ℝ j (F i) x) (hJ j hj x) ?_)
    filter_upwards [hb] with i hi
    obtain ⟨⟨A,ha⟩,hA⟩ := hi
    rw [← ha] at hA ⊢
    exact sharp_ten A hh' hc hA x (by omega)
  refine ⟨⟨f,hf,hfin,fun j hj x => ?_⟩,?_⟩
  · rw [hid j hj]
    exact (hs j hj x).1
  · change Converges _ F f
    intro j hj x v
    rw [hid j hj]
    exact hJ j hj x v

end
end ConformalQFT.Lattice.WeakJet
