import ConformalPhi4.UV.Prefix.Slice

/-! 同一周期算子在有限前缀上的估计。不假设此后仍处于临界盒。 -/
namespace ConformalPhi4.Volume
noncomputable section
open Flow.FC.UV (Through)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/- Volume/Products 的有限前缀形式。 -/
section
open MeasureTheory Finset Filter
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Reblock Extraction Cluster Polymer Classical
local instance (priority := high) productEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {r : Sm → ℝ} {K : Sm → Activities (a*P.L)}
omit [NeZero a] [NeZero P.L] in

lemma vp_bound_through {n : ℕ} (h : Through A g m n) (i : Site (a*P.L)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ φ, ‖(actual a A g m n φ).v i‖ ≤ b ∧
      ∀ ζ, ‖(actual a A g m n φ).p i ζ‖ ≤ b := by
  let c := D.P (scalingDimension ε) 0 1 0
  let t := (P.L:ℝ)^(-(2*scalingDimension ε))*c
  obtain ⟨B,hB⟩ := bare_bound (quartic_pos_through h) (massTerm A g m n) c i
  obtain ⟨C,hC⟩ := bare_bound (quartic_pos_through h) (massTerm A g m n) t i
  have hb := (norm_nonneg _).trans (hB 0)
  have hc := (norm_nonneg _).trans (hC 0)
  refine ⟨B+C,add_nonneg hb hc,fun φ => ⟨(hC _).trans (le_add_of_nonneg_left hb),fun ζ => ?_⟩⟩
  exact (norm_sub_le _ _).trans (add_le_add (hB _) (hC _))
variable (ha : 3 ≤ a) {n : ℕ} (h : Through A g m n)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (81*P.κ) (81*P.κ')) (hr : HasPowers γ r) (hk : NoiseBound a A r K)
    (hl : NoiseLocal a P.L K)
include ha h law H hr hk hl

theorem product_bound_through (S : Finset (Finset (Site (a*P.L)))) (I : Finset (Site (a*P.L)))
    (hd : PW (Apart Adj) id S) (X : Finset (Site a)) (hx : U S ⊆ children P.L X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ periodicSet a,
      Integrable (integrand A g m n K S I φ) γ ∧
      ‖∫ ζ, integrand A g m n K S I φ ζ ∂γ‖ ≤ C * reg P.κ X φ := by
  obtain ⟨b,hb,he⟩ := hk.product S hd
  choose c hc hc' using vp_bound_through (a := a) h
  let B := b * ∏ i ∈ I, c i
  have hB : 0 ≤ B := mul_nonneg hb (prod_nonneg (fun _ _ => hc _))
  let u := fun ζ => (r ζ ^ S.card)^3
  have hu : Integrable u γ := by simp only [u,← pow_mul]; exact hr.2 _
  have hu' (ζ) : 0 ≤ u ζ := pow_nonneg (pow_nonneg (hr.1 ζ) _) _
  let d : ℝ := 2 ^ (children P.L X).card
  refine ⟨B * ((∫ ζ, u ζ ∂γ) + d),mul_nonneg hB
    (add_nonneg (integral_nonneg hu') (pow_nonneg zero_le_two _)),fun φ hp => ?_⟩
  let F := integrand A g m n K S I φ
  have hm : Measurable F := by
    unfold F integrand
    change Measurable fun ζ => ((∏ Y ∈ S, K φ Y) * ∏ i ∈ I, (actual a A g m n φ).p i) ζ
    simp only [Pi.mul_apply,Finset.prod_apply]
    exact (Finset.measurable_prod _ (fun _ _ => local_meas (hl φ _))).mul
      (Finset.measurable_prod _ fun i _ => local_meas (actual_local n A g m φ i))
  let v := fun ζ => liftedG A X φ ζ ^ 3
  have hv : Integrable v γ ∧ (∫ ζ, v ζ ∂γ) ≤ d * reg P.κ X φ := by
    simp only [v,liftedG_cube]; exact periodic_triple ha law H X φ
  have hbnd : ∀ᵐ ζ ∂γ, ‖F ζ‖ ≤ B * (u ζ + v ζ) := by
    filter_upwards [law.2.2.2.2] with ζ hz
    rw [side_shell ha,← Nat.cast_mul] at hz
    have h₁ := (he φ hp ζ hz).trans (mul_le_mul_of_nonneg_left
      (reg_mono (mul_nonneg zero_le_two P.κp.le) hx _) (mul_nonneg hb (pow_nonneg (hr.1 ζ) _)))
    have h₂ : ‖(∏ i ∈ I, (actual a A g m n φ).p i) ζ‖ ≤ ∏ i ∈ I, c i := by
      rw [Finset.prod_apply,norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (hc' i φ).2 ζ)
    unfold F integrand
    rw [Pi.mul_apply,norm_mul]
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
    have heq : reg (2*P.κ) (children P.L X) (down P.L ε φ + ζ) = liftedG A X φ ζ ^ 2 := by
      rw [liftedG_eq A X hp hz,reg_pow]; norm_num
    rw [heq, mul_assoc b, mul_right_comm b]
    refine mul_le_mul_of_nonneg_left (cubic_bound (pow_nonneg (hr.1 ζ) _)
      (prod_nonneg fun _ _ => (Real.exp_pos _).le)) hB
  have hi := (hu.add hv.1).const_mul B
  have hi' : Integrable F γ := hi.mono' hm.aestronglyMeasurable hbnd
  refine ⟨hi', (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi'.norm hi hbnd).trans ?_)⟩
  rw [integral_const_mul,Pi.add_def,integral_add hu hv.1,mul_assoc B,add_mul]
  have hg : 1 ≤ reg P.κ X φ := one_le_prod (fun i _ => siteG_one P.κp.le φ i)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_right (integral_nonneg hu') hg) hv.2) hB

theorem admissible_through {φ : Sm} (hp : φ ∈ periodicSet a) :
    (actual a A g m n φ).Admissible γ (K φ) := by
  refine ⟨hl φ,fun S hs I _ => ?_⟩
  have hx : U S ⊆ children P.L (univ : Finset (Site a)) :=
    fun _ _ => mem_child_chart.mpr (mem_univ _)
  obtain ⟨_,_,hb⟩ := product_bound_through ha h law H hr hk hl S I (mem_fams.mp hs).2.2 univ hx
  exact (hb φ hp).1

end

/- Volume/Stability 的有限前缀形式。 -/
section
open MeasureTheory Finset
open scoped ENNReal
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Reblock Extraction Cluster Polymer Classical
local instance (priority := high) stabilityEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {r : Sm → ℝ} {K : Sm → Activities (a*P.L)}

theorem actual_stable_through (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n) (he : P.A*ε ≤ P.cL) :
    StableBlocks P.κ (small a) (fun φ => (actual a A g m n φ).grouped)
      (fun φ => (actual a A g m n φ).factor) := by
  intro i T ht φ hp
  let l := upper rep i
  have hl : l.lev = 1 := rfl
  have hi : residue a l = i := reduce_rep i
  let z : Finset Blk → ℂ := fun W => if project a W ∈ T then -1 else 0
  have hz (W) (_ : W ∈ sm P.L l) : ‖z W‖ ≤ 2 * (P.cL * (D.center P.L ε)⁻¹) := by
    have hb : 1 ≤ P.cL * (D.center P.L ε)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ A.S.pos,one_mul]
      exact A.S.range.2.trans he
    unfold z
    split_ifs <;> simp only [norm_zero,norm_neg,norm_one] <;> linarith
  have hs := (((A.J.H.extractionStability (1/64) (A.input g m n)
    (by norm_num) (by norm_num) (h.adm)).2.2.1 l hl).2 z hz)
  let x := restrictSmooth A.S.rg.σ A.S.rg.hσ {l} φ
  have hb := value_fieldNorm (b := 4) (by norm_num) ((by rw [show ENNReal.ofReal 4 = 4 by norm_num]; exact hs) :
    fieldNorm A.S.rg.h P.κ (fun ψ : BMS.Field A.S.rg.σ A.S.rg.hσ {l} =>
      Complex.exp (-coarsePotential P.L ε A.J.D.cov (A.input g m n).g (A.input g m n).m ψ -
        ∑ W ∈ sm P.L l, z W * (localZero A g m n W l +
          stepF₁ P.L ε A.J.D.cov A.J.M.P (A.input g m n) W l ψ))) ≤ ENNReal.ofReal 4) x
  let s := actual a A g m n φ
  have hf : (∏ W ∈ T, s.factor W i) =
      Complex.exp (-(∑ W ∈ sm P.L l, z W * (localZero A g m n W l + localField A g m n φ W l))) := by
    have ht' : ((small a).filter (fun W => i ∈ W)).filter (· ∈ T) = T := by
      ext W; rw [mem_filter]; exact and_iff_right_of_imp (fun hw => ht hw)
    have hu := small_prod ha P.odd.pos l (fun W => if W ∈ T then s.factor W i else 1)
    rw [hi] at hu
    conv_rhs at hu => rw [← prod_filter]
    have hu' : (∏ W ∈ sm P.L l, if project a W ∈ T then s.factor (project a W) i else 1) =
        ∏ W ∈ T, s.factor W i := by
      refine hu.trans (prod_congr ?_ (fun _ _ => rfl))
      convert ht' using 1
      congr!
    rw [← hu',← sum_neg_distrib,Complex.exp_sum]
    refine prod_congr rfl fun W hw => ?_
    by_cases hw' : project a W ∈ T
    · simp only [z,if_pos hw',neg_mul,one_mul,neg_neg]
      have hF := actual_extract_through ha h hp hl hw
      rw [← hF, Slice.blockF,hi]; rfl
    simp [z,hw']
  dsimp only
  rw [hf,actual_grouped A g m n hp,← Complex.exp_add,← sub_eq_add_neg]
  have hG : largeReg P.κ x = siteG P.κ φ i := by
    unfold x
    rw [largeReg_restrictSmooth,prod_singleton]; rfl
  rw [hG] at hb
  exact hb
variable (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n)
    (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (H : Strong A (81*P.κ) (81*P.κ')) (hr : HasPowers γ r) (hk : NoiseBound a A r K)
    (hl : NoiseLocal a P.L K)
include ha h law H hr hk hl

theorem integrated_growth_through (X : Finset (Site a)) :
    Growth P.κ X (fun φ => (actual a A g m n φ).integrated γ (K φ) X) := by
  unfold Slice.integrated 𝒮 Extraction.act
  apply Growth.sum
  intro C hc
  have hs := (mem_filter.mp hc).2
  by_cases ho : Ok Adj C
  · have hx : U C.toLeft ⊆ children P.L X := by
      intro x hx
      rw [mem_child_chart,← hs]
      exact mem_supp_cl (mem_union_left _ hx)
    obtain ⟨B,hB,hb⟩ := product_bound_through (by omega) h law H hr hk hl C.toLeft C.toRight ho.1 X hx
    choose c hc' h' using vp_bound_through (a := a) h
    let S := units (parent a P.L) univ X \ occ C
    refine ⟨B * ∏ i ∈ S, c i,mul_nonneg hB (prod_nonneg fun i _ => hc' i),fun φ hp => ?_⟩
    simp only [wgt,if_pos ho,hs,Extraction.wt,norm_mul,norm_prod]
    rw [mul_right_comm B]
    exact mul_le_mul (hb φ hp).2
      (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (h' i φ).1))
      (prod_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg hB (reg_pos ..).le)
  simp only [wgt,if_neg ho]
  exact Growth.zero _ _

theorem output_growth_through (he : P.A*ε ≤ P.cL) (X : Finset (Site a)) :
    Growth P.κ X (fun φ => (actual a A g m n φ).output γ (K φ) X) := by
  have hs := (actual_stable_through ha h he).extract (fun _ _ _ => Complex.exp_ne_zero _)
    (K := fun φ => (actual a A g m n φ).integrated γ (K φ))
    (integrated_growth_through ha h law H hr hk hl) univ X
  have hv (φ : Sm) (i : Site a) : (actual a A g m n φ).vac i = (actual a A g m n 0).vac i := by
    simp only [Slice.vac,actual,Slice.initial]
  unfold Slice.output
  simp_rw [hv]
  exact hs.const_mul ((∏ i ∈ X, (actual a A g m n 0).vac i)⁻¹)

end

/- Volume/Admissibility 的有限前缀形式。 -/
section
open MeasureTheory Finset
open Flow Flow.FC Flow.FC.DCutoff BMS Polymer Classical
local instance (priority := high) admissEqThrough (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}
  {r : Sm → ℝ} {K J : Sm → Activities (a*P.L)} {j : E3 → ℝ}
variable (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n)
    (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)
include ha h H in

theorem ProductInput.admissible_through (hk : ProductInput a A r K) (hr : HasPowers (lawAt A a) r)
    {φ : Sm} (hp : φ ∈ periodicSet a) :
    (actual a A g m n φ).Admissible (lawAt A a) (K φ) :=
  Volume.admissible_through (by omega) h (lawAt_spec A a) H hr hk.bound hk.localize hp
include ha h H he in

theorem ProductInput.output_through (hk : ProductInput a A r K) (hr : HasPowers (lawAt A a) r) :
    Controlled P.κ (fun X φ => (actual a A g m n φ).output (lawAt A a) (K φ) X) := by
  have := (lawAt_spec A a).1
  refine ⟨local_of_parametric _ ?_,output_growth_through ha h (lawAt_spec A a) H hr hk.bound hk.localize he⟩
  exact fun β _ u X hu => actual_meas A g m n hu (k := K ∘ u) (hk.meas β u X hu)
include h H he

theorem torusK_controlled_through (ha : 29 ≤ a) : Controlled P.κ (torusK A g m n a) := by
  induction n generalizing a with
  | zero =>
    rw [torusK_zero]
    exact ⟨fun _ => Subring.zero_mem _,fun _ => Growth.zero _ _⟩
  | succ n ih =>
    have prev := h.prev
    have hu := (ih (a := a*P.L) prev (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))).mono
      (by linarith [P.κp] : P.κ ≤ 2*P.κ)
    rw [torusK]
    exact (hu.unweighted (A := A) (r := fun _ => 1) (fun _ => le_rfl)).output_through
      ha prev H he (powers_one A a)
include ha in

theorem torusK_admissible_through (law : ShellLaw D (scalingDimension ε) a P.L γ)
    {φ : Sm} (hp : φ ∈ periodicSet a) :
    (actual a A g m n φ).Admissible γ (inNoise (L := P.L) ε φ (torusK A g m n (a*P.L))) := by
  have hu := (torusK_controlled_through h H he (a := a*P.L)
    (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))).mono (by linarith [P.κp] : P.κ ≤ 2*P.κ)
  rw [law.unique (lawAt_spec A a)]
  exact (hu.unweighted (A := A) (r := fun _ => 1) (fun _ => le_rfl)).admissible_through
    ha h H (powers_one A a) hp

end

/- Volume/Integrands 的有限前缀形式。 -/
section
open MeasureTheory ProbabilityTheory Finset
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Tiling Polymer Extraction Ins Classical
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {j : E3 → ℝ} {φ : Sm} {x y : Site (a*P.L)} {w w' : Activities (a*P.L)}
variable (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n)
    (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)
    (hp : φ ∈ periodicSet a) (hw : Controlled (2*P.κ) w) (hw' : Controlled (2*P.κ) w')
    (hj : Ward1.BC j) (hs : SupportsSource a P.L w j)
    (hx : At x w) (hy : At y w')
include ha h H he hp

theorem density₀_step_through :
    integrate P.L (scalingDimension ε) (lawAt A a) (density₀ (a*P.L) A g m n) φ =
      vacuum a A g m n * density₀ a A g m (n+1) φ := by
  have hl := lawAt_spec A a
  have hh := Slice.step (by omega) (by exact_mod_cast P.L1) hl
    (actual_local n A g m φ) (torusK_admissible_through ha h H he hl hp)
  change (∫ ζ, Z (actual a A g m n φ).fine (noiseK a A g m n φ) ζ ∂lawAt A a) =
    _ * Z _ ((actual a A g m n φ).output _ (noiseK a A g m n φ)) at hh
  rw [actual_coarse_through ha h hp,output_eval,vacuum_eq] at hh
  simp_rw [Z_eval,fine_eq] at hh
  unfold integrate density₀ blend
  rw [pow_one]
  exact hh

end

/- Volume/DensityInt 的有限前缀形式。 -/
section
open MeasureTheory ProbabilityTheory Finset
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {j : E3 → ℝ} {φ : Sm} {x y : Site (a*P.L)} {w w' : Activities (a*P.L)}
  (ha : 29 ≤ a) {n : ℕ} (h : Through A g m n)
  (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)
  (hp : φ ∈ periodicSet a) (hw : Controlled (2*P.κ) w) (hw' : Controlled (2*P.κ) w')
  (hj : Ward1.BC j) (hs : SupportsSource a P.L w j)
  (hx : At x w) (hy : At y w')
include ha h H he hp

theorem int₀_through :
    Integrable (shellEval A φ (density₀ (a*P.L) A g m n)) (lawAt A a) := by
  have hl := lawAt_spec A a
  have hh := (torusK_admissible_through ha h H he hl hp).integral (by omega) (by exact_mod_cast P.L1) hl
  have hf : shellEval A φ (density₀ (a*P.L) A g m n) =
      Z (actual a A g m n φ).fine (noiseK a A g m n φ) := by
    funext ζ; rw [Z_eval,fine_eq,shellEval,density₀,blend,pow_one]; rfl
  rw [hf]; exact hh

end

/- Volume/Early 的有限前缀形式。 -/
section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q : ℕ} {γ : Measure Sm} [NeZero P.L] {φ : Sm}
variable (room : MarkRoom A) (he : P.A*ε ≤ P.cL)
    (ha : 29 ≤ q+3) (hp : φ ∈ periodicSet ↑(q+3:ℕ))
include room he ha hp

theorem early_bulk_through (i l : ℕ) (hc : Through A g m (i+l)) :
    Route A q l (early A q l (bulkF A g m i) φ)
      (emptyVac A g m q i l * density₀ (q+3) A g m (i+l) φ) := by
  induction l generalizing i with
  | zero =>
    rw [Route,early,emptyVac,one_mul,shrink_zero,add_zero]; rfl
  | succ l ih =>
    have h₀ := ha.trans (sideAt_ge P.odd.pos q l)
    rw [emptyVac,mul_assoc,show i+(l+1)=i+1+l by omega]
    have hi : Through A g m i := fun j hj => hc j (by omega)
    refine early_step A hp (F := density₀ (sideAt P.L q l * P.L) A g m i)
      (G := density₀ (sideAt P.L q l) A g m (i+1)) (ih (i+1) (by rw [show i+1+l=i+(l+1) by omega]; exact hc))
      (fun _ h => int₀_through h₀ hi room.triple he h) (fun _ h => density₀_step_through h₀ hi room.triple he h)

end

open MeasureTheory Flow Flow.FC DCutoff BMS Tiling

theorem front_bulk_through {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
    {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
    (room : MarkRoom A) (he : P.A*ε ≤ P.cL) {n : ℕ} (hc : Through A g m n) :
    Front A g m n (bulkF A g m 0) (bulkF A g m n) := by
  intro q ha φ hp
  simpa only [zero_add,bulkF] using early_bulk_through room he ha hp 0 n (by simpa using hc)

end
end ConformalPhi4.Volume
