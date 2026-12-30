import ConformalQFT.BridgeFinish
import ConformalQFT.BridgePass
import ConformalQFT.BridgePhysical
import ConformalQFT.BridgeShift

/-! First take a large period at each fixed depth. This transfers
the growth estimate from the quotient to the ordinary recursion.
The numerical error for the last shell tends to zero independently
of the starting depth. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh.Quotient (expCost expCost_pos)
open Mesh.Quotient.Ordinary (OnMark continuousRun)
open Mesh.Quotient.Marks (price price_pos major_sum summable_major)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option Elab.async false
attribute [local irreducible] RG.Shell.step Dg Volume.fibreLoss
  transfer law advance march plain continuousRun

def Approximation (L : ℕ) [NeZero L] (ε b m : ℝ) (C U : Sm) (s : ℕ) (f : Test)
    (w : ℕ → ℂ) :=
  ∃ (z : ℕ → ℕ → ℂ) (e : ℕ → ℝ) (M : ℝ), (∀ n i, ‖z n i‖ ≤ M) ∧
    (∀ i, Tendsto (fun n => z n i) atTop (𝓝 (w i))) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ n i, Near L ε (n+s) (n+s+(i+1)) b m C U f (z n i) (e i)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε b m T M R : ℝ} (A : D.Dynamics P ε) [NeZero P.L] {n i s : ℕ}
    {C H : Sm} {B : Finset Blk} {f : Test}

def series (J : A.S.rg.Shell) (v : A.S.rg.Point) (B : Finset Blk) (f : Test) (V : Sm)
    (i : ℕ) := (factor f V:ℂ) *
  (continuousRun P.L ε J.D.cov J.M.P (A.S.rg.input v) B f V i).1

def Convergence (J : A.S.rg.Shell) (x : ℕ → A.S.rg.Point) (v : A.S.rg.Point) :=
  ∀ {B : Finset Blk} (f : Test), IsPoly P.L 0 B → HasCompactSupport f →
    (∀ z ∈ tsupport f, Mesh.Quotient.Located B z) →
    ∀ (H : ℕ → Sm) (V : Sm), (∀ X : Finset Blk,
      Tendsto (fun n => restrictSmooth 6 (by decide) X (H n)) atTop
        (𝓝 (restrictSmooth 6 (by decide) X V))) →
    let r := fun n => plain A (fun _ => J) (fun i => x (n+i)) B f (H n)
    (∀ i (X : Finset Blk), Volume.Level X → OnMark P.κ X (fun n => (r n i).2 X)) →
    ∀ i, Tendsto (fun n => (r n i).1) atTop
      (𝓝 (continuousRun P.L ε J.D.cov J.M.P (A.S.rg.input v) B f V i).1)

def Convergent :=
  ∀ (J : A.S.rg.Shell) (x : ℕ → A.S.rg.Point) (v : A.S.rg.Point),
    Trajectory A J x → Tendsto (fun n => A.S.rg.size (x n-v)) atTop (𝓝 0) → Convergence A J x v

lemma path_exists (h : Estimates A T) (J : A.S.rg.Shell) (hJ : J.D.Cp = J.D.C)
    (x : ℕ → A.S.rg.Point) (hx : Trajectory A J x) (n : ℕ)
    {U : Family} (hu : valid A (x n) J.D.C U) :
    ∃ K, K 0 = U ∧ ∀ i, Path A (fun _ => J) (fun l => x (n+l)) K i := by
  let K := Nat.rec (motive := fun _ => Family) U (fun i => advance A J (x (n+i)))
  have he (i) : K (i+1) = advance A J (x (n+i)) (K i) := by rfl
  have hv (i) : valid A (x (n+i)) J.D.C (K i) := by
    induction i with
    | zero => exact hu
    | succ i ih =>
      have ht := advance_valid A J _ h.2.2.2.1 h.2.2.1.toRoom
        ((hx _).1.trans (by norm_num)) ih
      rw [hJ,(hx _).2,← he] at ht
      exact ht
  exact ⟨K,rfl,fun _ => ⟨fun j _ => ⟨(hx _).1,hv j⟩,
    fun j _ => ⟨(hx _).2,hJ,(he j).symm⟩⟩⟩

lemma plain_bound (h : Estimates A T) (hd : IsPoly P.L 0 B)
    (hf : HasCompactSupport f) (hl : ∀ z ∈ tsupport f, Mesh.Quotient.Located B z)
    (hM : 0 < M) (hm : Volume.mass (f ∘ DCutoff.euclid) ≤ M) (hr : 0 < R)
    {J : ℕ → A.S.rg.Shell} {x : ℕ → A.S.rg.Point} {K : ℕ → Family}
    (hw : Path A J x K i) (hH : Volume.Confined B H)
    (hreg : largeReg (2*P.κ) (restrictSmooth 6 (by decide) B H) ≤ R)
    {X : Finset Blk} (hx : Volume.Level X) :
    let W := (plain A J x B f H i).2
    Mesh.Quotient.Ordinary.Reads W ∧
      ∀ φ, ‖W X φ‖ ≤ (bound P B T M R i).2 * largeReg (2*P.κ) (restrictSmooth 6 (by decide) X φ) := by
  intro W
  have hv := readable A J x K hd hf hl H i hw
  have hag := agreement A h.2.2.2.1 hd hf hl i X hx
  have hmass := march_bound A h hd (Agree.located hf hl) hM hm hr hH hreg hw
  obtain ⟨a,ha,h₁,h₂,h₃⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hag.and (hmass.and (local_bound A hx)))).exists
  let _ : NeZero a := ⟨ha.ne'⟩
  exact ⟨hv,h₃ h₂.2.2.2 (h₁ J x K hw H hH).2 hv⟩

omit [NeZero P.L] in
lemma bound_limits (ht : 0 < T) (hM : 0 < M) (hr : 0 < R) (hd : IsPoly P.L 0 B) :
    (∃ K, ∀ i, (bound P B T M R i).1 ≤ K) ∧
      Tendsto (fun i => (bound P B T M R i).2) atTop (𝓝 0) := by
  have h := summable_major P.odd (by have := P.L180; omega) hd ht
    (expCost_pos N.K₁ M).le hM.le (mul_pos hr (price_pos P.odd.pos B.card))
  have hs : Tendsto (fun i => (bound P B T M R i).1) atTop
      (𝓝 (∑' i, (bound P B T M R i).2)) :=
    h.hasSum.tendsto_sum_nat.congr fun i => (major_sum ..).symm
  obtain ⟨K,hK⟩ := hs.bddAbove_range
  exact ⟨⟨K,fun i => hK (Set.mem_range_self _)⟩,h.tendsto_atTop_zero⟩

theorem approximate (h : Estimates A T) (hb : 0 < b)
    (I J : A.S.rg.Shell) (hi : I.D.Cp = I.D.C) (hj : J.D.C = I.D.C) (hj' : J.D.Cp = A.J.D.C)
    (x : ℕ → A.S.rg.Point) (hx : Trajectory A I x)
    (hp : ∀ n, More A b m C (n+s) (x n) I.D.C)
    (hy : ∀ i, A.S.rg.size (J.flow.f (x i)) ≤ 1/4)
    (v : A.S.rg.Point) (hv : Convergence A I x v)
    (hd : IsPoly P.L 0 B) (hf : HasCompactSupport f)
    (hl : ∀ z ∈ tsupport f, Mesh.Quotient.Located B z)
    (H : ℕ → Sm) (V : Sm) (hc : ∀ n, Volume.Confined B (H n))
    (he : ∀ n z, DCutoff.eval (H n) z = shiftBy P.L ε (n+s) C I.D.C f z)
    (hH : ∀ X : Finset Blk, Tendsto (fun n => restrictSmooth 6 (by decide) X (H n)) atTop
      (𝓝 (restrictSmooth 6 (by decide) X V)))
    (ht : Tendsto (fun n => factor f (H n)) atTop (𝓝 (factor f V))) :
    Approximation P.L ε b m C A.J.D.C s f (series A I v B f V) := by
  obtain ⟨R,hR⟩ := (((Mesh.large_continuous (X := B) (2*P.κ)).tendsto _).comp (hH B)).bddAbove_range
  have hr (n) : largeReg (2*P.κ) (restrictSmooth 6 (by decide) B (H n)) ≤ R :=
    hR (Set.mem_range_self n)
  have hr' : 0 < R := (Real.exp_pos _).trans_le (hr 0)
  let M := Volume.mass (f ∘ DCutoff.euclid)+1
  have hm : Volume.mass (f ∘ DCutoff.euclid) ≤ M := le_add_of_nonneg_right zero_le_one
  have hM : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ => abs_nonneg _) one_pos
  let r := fun n => plain A (fun _ => I) (fun i => x (n+i)) B f (H n)
  let d := bound P B T M R
  have hpos := positive (P := P) (B := B) h.2.1 hM hr'
  have hw (n) : ∃ K, Prefix A b m C (n+s) (x n) I.D.C (K 0) ∧
      ∀ i, Path A (fun _ => I) (fun l => x (n+l)) K i := by
    obtain ⟨U,hU⟩ := hp n
    obtain ⟨K,he',hK⟩ := path_exists A h I hi x hx n hU.1
    exact ⟨K,he'.symm ▸ hU,hK⟩
  have hpass := hv f hd hf hl H V hH (by
    intro i X hX
    refine ⟨(d i).2,(hpos i).2.le,Eventually.of_forall fun n => ?_⟩
    obtain ⟨K,_,hK⟩ := hw n
    obtain ⟨hread,hb'⟩ := plain_bound A h hd hf hl hM hm hr' (hK i) (hc n) (hr n) hX
    exact ⟨fun β _ u => hread β u X hX,hb'⟩)
  have hz (n i) : ‖(r n i).1‖ ≤ (d i).1 ∧
      Near P.L ε (n+s) (n+s+(i+1)) b m C A.J.D.C f
        ((factor f (H n):ℂ) * (r n i).1) (factor f (H n) * ((d (i+1)).2+(d i).2)) := by
    obtain ⟨K,h₀,hK⟩ := hw n
    exact final_shell A h hb hd hf hl hM hm hr' (hc n) (hr n) (he n) h₀ (hK i) J hj hj' (hy _)
  obtain ⟨Y,hY⟩ := ht.bddAbove_range
  have hy₀ (n) : factor f (H n) ≤ Y := hY (Set.mem_range_self n)
  obtain ⟨⟨Z,hZ⟩,hd'⟩ := bound_limits h.2.1 hM hr' hd
  refine ⟨fun n i => (factor f (H n):ℂ) * (r n i).1,fun i => Y*((d (i+1)).2+(d i).2),
    Y*Z,fun n i => ?_,fun i => (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul
      (hpass i),?_,fun n i => ?_⟩
  · have hf' : 0 < factor f (H n) := Real.exp_pos _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hf'.le]
    exact mul_le_mul (hy₀ _) ((hz n i).1.trans (hZ i)) (norm_nonneg _) (hf'.le.trans (hy₀ n))
  · simpa only [add_zero,mul_zero] using!
      ((hd'.comp (tendsto_add_atTop_nat 1)).add hd').const_mul Y
  filter_upwards [(hz n i).2] with a hne _
  obtain ⟨γ,hγ,hb'⟩ := hne
  exact ⟨γ,hγ,hb'.trans (mul_le_mul_of_nonneg_right (hy₀ n)
    (add_nonneg (hpos _).2.le (hpos _).2.le))⟩

end
end ConformalQFT.Lattice.Bridge
