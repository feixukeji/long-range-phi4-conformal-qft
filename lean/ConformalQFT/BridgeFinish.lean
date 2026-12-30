import ConformalQFT.BridgeObserve

/-! The last field is zero. After one further shell, an insertion
with small weighted total contributes a uniformly small error to the
ratio, even when this last shell changes the decomposition. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (shrink down wrap)
open DCutoff (periodicSet)
open FluctuationLaw (smearSource)
open Mesh.Quotient (PairData source)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] Dg Volume.fibreLoss RG.Shell.step
  transfer law advance bound gas marked weighted bare

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε b m T M R : ℝ} (A : D.Dynamics P ε) [NeZero P.L] {n i a : ℕ} [NeZero a]
    {C H : Sm} {y : A.S.rg.Point} {B : Finset Blk} {f : Test}

omit [NeZero P.L] in
lemma value_zero (y : A.S.rg.Point) (c : ℝ) (K : Volume.Activities a)
    (i : ℕ) (f : Test) (p : PairData a) :
    value A y c K (source P.L ε (smear f) i) p 0 =
      p.1 * gas A y c K 0 + marked A y c K p.2 0 := by
  have he (k : ℕ) : source P.L ε (smear f) k 0 = 0 := by
    induction k with
    | zero => simp [source,smear,smearSource]
    | succ k ih => rw [source,Function.comp_apply,down,map_zero,ih]
  rw [value,Mesh.Quotient.exponent,he,Real.exp_zero,Complex.ofReal_one,one_mul]

lemma finish {K : Family} (h : Estimates A T) (ha : 29 ≤ a)
    (hy : A.S.rg.size y ≤ 1/4) (hk : valid A y A.J.D.C K)
    {p : PairData a} (hp : Tracked A B T M R i p)
    (ho : Observation A b m C n f H i y A.J.D.C K a p) :
    ∃ γ, BandLaw P.L ε (n+i) C A.J.D.C a γ ∧
      ‖ratio P.L ε n (n+i) b m C f a γ - (factor f H:ℂ) * p.1‖ ≤
        factor f H * (bound P B T M R i).2 := by
  obtain ⟨_,γ,z,hγ,hz,hF⟩ := ho
  obtain ⟨hu,he⟩ := hk a ha
  obtain ⟨hne,hout⟩ := terminal A y ha (hy.trans (by norm_num)) h.2.2.1 hu he
  have h₀ := hp.2.2.2.terminal_mark y hout
  obtain ⟨hv,hw⟩ := hF 0 (Volume.periodic_zero a)
  simp only [map_zero,zero_add,value_zero] at hv hw
  refine ⟨γ,hγ,?_⟩
  rw [ratio,hw,hv]
  let Z := gas A y (A.J.D.cov.C 0) (K a) 0
  let W := marked A y (A.J.D.cov.C 0) (K a) p.2 0
  have hn : Z ≠ 0 := hne
  have heq : (factor f H:ℂ) * z * (p.1*Z+W) / (z*Z) - factor f H * p.1 =
      factor f H * (W / Z) := by field_simp; ring
  have hf : 0 < factor f H := Real.exp_pos _
  rw [heq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hf.le]
  exact mul_le_mul_of_nonneg_left h₀ hf.le

variable (h : Estimates A T) (hb : 0 < b)
    {J : ℕ → A.S.rg.Shell} {x : ℕ → A.S.rg.Point} {K : ℕ → Family}
    (hd : IsPoly P.L 0 B) (hf : HasCompactSupport f)
    (hl : ∀ z ∈ tsupport f, Mesh.Quotient.Located B z)
    (hM : 0 < M) (hm : Volume.mass (f ∘ DCutoff.euclid) ≤ M) (hr : 0 < R)
    (hH : Volume.Confined B H)
    (hreg : largeReg (2*P.κ) (restrictSmooth 6 (by decide) B H) ≤ R)
    (he : ∀ z, DCutoff.eval H z = shiftBy P.L ε n C (J 0).D.C f z)
    (hpre : Prefix A b m C n (x 0) (J 0).D.C (K 0))
    (hw : Path A J x K i)
include h hb hd hf hl hM hm hr hH hreg he hpre hw

theorem observe_path :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
      let p := march A J x K B (smear f) (wrapped hH) i a
      Tracked A B T M R i p ∧ Observation A b m C n f H i (x i) (J i).D.C (K i) a p := by
  induction i with
  | zero =>
    have hh := march_bound A h hd (Agree.located hf hl) hM hm hr hH hreg hw
    filter_upwards [hh,observe_start A hb hpre hf hH he] with a hu hv _ p
    refine ⟨hu,?_⟩
    unfold p; rw [march]
    exact hv
  | succ i ih =>
    have ht : Tendsto (fun a => a*P.L) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ P.odd.pos) tendsto_id
    filter_upwards [eventually_ge_atTop 29,ht.eventually (ih (Agree.prev A hw))]
      with a ha hmarch _ p
    obtain ⟨hp,hobs⟩ := hmarch
    obtain ⟨hy,hk⟩ := hw.1 i (by omega)
    obtain ⟨hx,hc,hk'⟩ := hw.2 i (by omega)
    have hy' : A.S.rg.size ((J i).flow.f (x i)) ≤ 1/4 := by
      rw [hx]; exact (hw.1 _ le_rfl).1
    obtain ⟨hnext,_,ho⟩ := observe_next A h hb (J i) (J (i+1)) hc hy hy' hk ha hd hf
      (Agree.located hf hl) hM hm hr hp hobs
    rw [hx,hc,hk'] at ho
    unfold p
    rw [march]
    exact ⟨hnext,ho⟩

theorem final_shell (I : A.S.rg.Shell) (hI : I.D.C = (J i).D.C) (hI' : I.D.Cp = A.J.D.C)
    (hy' : A.S.rg.size (I.flow.f (x i)) ≤ 1/4) :
    let z := (plain A J x B f H i).1
    ‖z‖ ≤ (bound P B T M R i).1 ∧
      Near P.L ε n (n+(i+1)) b m C A.J.D.C f ((factor f H:ℂ)*z)
        (factor f H * ((bound P B T M R (i+1)).2 + (bound P B T M R i).2)) := by
  intro z
  have hobs := observe_path A h hb hd hf hl hM hm hr hH hreg he hpre hw
  have hag := agreement A h.2.2.2.1 hd hf hl i ∅ (fun _ h => (notMem_empty _ h).elim)
  constructor
  · obtain ⟨a,ha,ht,ha'⟩ := ((eventually_gt_atTop 0).and (hobs.and hag)).exists
    let _ : NeZero a := ⟨ha.ne'⟩
    have he' := (ha' J x K hw H hH).1
    unfold z
    rw [← he']
    exact ht.1.2.2.1
  have ht : Tendsto (fun a => a*P.L) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ P.odd.pos) tendsto_id
  filter_upwards [eventually_ge_atTop 29,ht.eventually hobs,ht.eventually hag] with a ha ht' hu _
  obtain ⟨hy,hk⟩ := hw.1 _ le_rfl
  obtain ⟨hp,ho⟩ := ht'
  rw [← hI] at hk ho
  obtain ⟨hp',hi,hv⟩ := observe_next A h hb I A.J hI' hy hy' hk ha hd hf
    (Agree.located hf hl) hM hm hr hp ho
  have hv' := advance_valid A I _ h.2.2.2.1 h.2.2.1.toRoom (hy.trans (by norm_num)) hk
  rw [hI'] at hv hv'
  obtain ⟨γ,hγ,he'⟩ := finish A h ha hy' hv' hp' hv
  refine ⟨γ,hγ,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he' ?_).trans_eq (mul_add ..).symm)⟩
  have hf' : 0 < factor f H := Real.exp_pos _
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hf'.le]
  unfold z
  rw [← (hu J x K hw H hH).1]
  exact mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le

end
end ConformalQFT.Lattice.Bridge
