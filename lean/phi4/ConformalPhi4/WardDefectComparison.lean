import ConformalPhi4.WardVacuumComparison

/-! Recenter the integrated two-point term, identify the projected even response and choose the spectral parameters. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}
open Dynamics.Frame
open Ward1 (v1 NN UM)
variable {Δ μ c : ℝ} {L q : ℕ} {γ : ℕ → Measure Sm} {W : ℕ → Sm → ℝ}

lemma fixed_um {Q : Measure Sm} [IsProbabilityMeasure Q] {h : Sm → E3 → ℝ} (H : UM Q h) (x : E3) :
    UM Q (fun φ _ => h φ x) := by
  refine ⟨(H.meas_at x).comp measurable_fst,fun p => ?_⟩
  obtain ⟨B,hB⟩ := H.mom p
  exact ⟨B,fun _ => hB x⟩

lemma shellBC (D : DCutoff) : Ward1.BC (D.shell : E3 → ℝ) :=
  Ward1.BC.ofCont (sm_cont D.shell) D.shell_compact

lemma defect_sample {Q : Measure Sm} (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : D.Gaussian Δ L (n+l) q Q) (hf : HasCompactSupport f) (m c : ℝ) :
    let w := weightAt D Δ g m L n l f q
    Integrable (fun φ => w φ * defectField D Δ g m c φ) Q ∧
      avg Q w (defectField D Δ g m c) =
        avg Q w (fun φ => NN Δ g m c ((φ:E3 → ℝ) 0)) +
        1/2 * ∫ y, (D.shell : E3 → ℝ) y * avg Q w (atPair (pairPoly g m c) 0 y) := by
  intro w
  have := law.1
  obtain ⟨C,_,hC⟩ := gaussian_GF hL hd law
  have hw : UM Q (fun φ _ => w φ) := weight_um (γ := fun _ => Q) (q := q) (n := n) (m := l) hL hg law hC hf m
  have hn := (hw.mul (um_transport hC Δ g m c)).integrable 0
  have hv := Ward1.um_v1 (g := g) (μ := m) (c := c) hC
  let H := fun (φ : Sm) (y : E3) => atPair (pairPoly g m c) 0 y φ
  have hH : UM Q H := (fixed_um hv 0).mul hv
  let G := fun φ => ∫ y, (D.shell : E3 → ℝ) y * H φ y
  have hG : Integrable (fun φ => w φ * G φ) Q := by
    refine ((hw.mul hH).int_int (shellBC D)).congr (Eventually.of_forall fun φ => ?_)
    dsimp only [G]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)
  let V := fun (φ : Sm) => NN Δ g m c ((φ:E3 → ℝ) 0)
  have e (φ) : w φ * defectField D Δ g m c φ = w φ * V φ + 1/2 * (w φ * G φ) := by
    have h : G φ = v1 g m c ((φ:E3 → ℝ) 0) *
        (∫ z, (D.shell : E3 → ℝ) z * v1 g m c ((φ:E3 → ℝ) z)) := by
      unfold G H atPair pairPoly
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)
    rw [h,defectField]
    unfold V; ring
  refine ⟨(hn.add (hG.const_mul (1/2))).congr (Eventually.of_forall fun φ => (e φ).symm),?_⟩
  have hg' : avg Q w G = ∫ y, (D.shell : E3 → ℝ) y * avg Q w (atPair (pairPoly g m c) 0 y) :=
    avg_single hw hH (shellBC D)
  rw [← hg']
  simp only [avg,e]
  rw [integral_add hn (hG.const_mul _),integral_const_mul,add_div,mul_div_assoc]

end
end ConformalPhi4.Limit
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}
open Dynamics.Frame
open Ward1 (v1 NN UM)
variable {Δ μ c : ℝ} {L q : ℕ} {γ : ℕ → Measure Sm} {W : ℕ → Sm → ℝ}

lemma move_pair_sample (hL : 1 ≤ L) (law : D.Gaussian Δ L (n+l) q (γ q))
    (hf : HasCompactSupport f) (x : R3) {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G))
    (y : E3) (g m : ℝ) :
    sample γ (weightAt D Δ g m L n l (Initial.recenter f hf x)) (atPair G 0 y) q =
      sample γ (weightAt D Δ g m L n l f)
        (atPair G ((L:ℝ)^n • x.ofLp) (y+(L:ℝ)^n • x.ofLp)) q := by
  have h : Measurable (atPair G 0 y) := hG.measurable.comp ((ev_meas_at 0).prodMk (ev_meas_at y))
  have h' := translate_sample hL law g m hf x _ h
  simp only [Function.comp_def,atPair,translate_apply,zero_add] at h'
  exact h'

def localDefect (D : DCutoff) (Δ g m c : ℝ) (γ : ℕ → Measure Sm) (W : ℕ → Sm → ℝ) (z : E3) :=
  onePoint γ W (NN Δ g m c) z + 1/2 * ∫ y, (D.shell : E3 → ℝ) y * twoPoint γ W g m c z (y+z)

lemma recentered_defect (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (law : ∀ q, D.Gaussian Δ L (n+l) q (γ q)) (hf : HasCompactSupport f) (x : R3)
    (h : DegreeSix γ (weightAt D Δ g m L n l f)) (c : ℝ) :
    let W := weightAt D Δ g m L n l f
    Tendsto (sample γ (weightAt D Δ g m L n l (Initial.recenter f hf x))
      (defectField D Δ g m c)) atTop
      (𝓝 (localDefect D Δ g m c γ W ((L:ℝ)^n • x.ofLp))) := by
  intro W
  have hp (q) := (law q).1
  let z := (L:ℝ)^n • x.ofLp
  have hr : HasCompactSupport (Initial.recenter f hf x) := hf.comp_homeomorph (Homeomorph.addRight x)
  have hw := weightAt_meas D Δ g m hL n l hf
  have ht : Continuous (Function.uncurry (fun t _ : ℝ => NN Δ g m c t)) :=
    (Ward1.NN_cont ..).comp continuous_fst
  have h₁ := (h.transport Δ g m c).tendsto z (0+z)
  have h₂ := (h.pair g m c).spread (x := fun _ : E3 => z) (y := fun y : E3 => y+z)
    hw (pair_cont ..) measurable_const (measurable_id.add_const _) (shellBC D).integrable
  refine (h₁.add (h₂.const_mul (1/2))).congr fun q => ?_
  have he := (defect_sample hL hd hg (law q) hr m c).2
  conv_rhs => rw [sample,he]
  refine congrArg₂ (· + ·) (move_pair_sample hL (law q) hf x ht 0 g m).symm
    (congrArg ((1/2:ℝ) * ·) (integral_congr_ae (Eventually.of_forall fun y => ?_)))
  exact congrArg (_ * ·) (move_pair_sample hL (law q) hf x (pair_cont ..) y g m).symm

end
end ConformalPhi4.Limit
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}
open Dynamics.Frame
open Ward1 (v1 NN UM)
variable {Δ μ c : ℝ} {L q : ℕ} {γ : ℕ → Measure Sm} {W : ℕ → Sm → ℝ}

lemma centered_difference [∀ q, IsProbabilityMeasure (γ q)] {W₀ : ℕ → Sm → ℝ}
    (h : DegreeSix γ W) (h₀ : DegreeSix γ W₀) (hw : ∀ q, Measurable (W q))
    (hw₀ : ∀ q, Measurable (W₀ q)) (D : DCutoff) (Δ g m c : ℝ) (z : E3) :
    localDefect D Δ g m c γ W z - localDefect D Δ g m c γ W₀ z =
    defect D (fields γ W W₀ Δ g m c) z := by
  have hi {w : ℕ → Sm → ℝ} (hd : DegreeSix γ w) (hm : ∀ q, Measurable (w q)) :
      Integrable (fun y => (D.shell : E3 → ℝ) y * twoPoint γ w g m c z (y+z)) := by
    have h' := (hd.pair g m c).field (x := fun _ : E3 => z) (y := fun y : E3 => y+z)
      hm (pair_cont g m c) measurable_const (measurable_id.add_const z)
    exact h'.integrable (shellBC D).integrable
  have he : (∫ y, D.u (euclid (z-y)) * (twoPoint γ W g m c z y - twoPoint γ W₀ g m c z y)) =
      (∫ y, (D.shell : E3 → ℝ) y * twoPoint γ W g m c z (y+z)) -
      (∫ y, (D.shell : E3 → ℝ) y * twoPoint γ W₀ g m c z (y+z)) := by
    rw [← integral_sub (hi h hw) (hi h₀ hw₀)]
    conv_lhs => rw [← integral_add_right_eq_self _ z]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hh : D.u (euclid (z-(y+z))) = (D.shell : E3 → ℝ) y := by
      rw [show z-(y+z) = -y by abel,map_neg,D.shell_eq]
      exact D.u_invariant (LinearIsometryEquiv.neg ℝ) _
    dsimp only
    rw [hh,mul_sub]
  simp only [defect,fields,Pi.sub_apply,he,localDefect]
  ring

end
end ConformalPhi4.Limit
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}
open Dynamics.Frame
variable {C B : ℝ} {U : PairPlan P} {F : Dynamics.Frame A g m C B}
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)
    (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε) (hg : 0 < g)
    {γ : ℕ → Measure Sm} (law : ∀ q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ q))
    (ctx : F.Context U) (hd : DegreeSix γ (weightAt D (scalingDimension ε) g m P.L n l f))
    (hd₀ : DegreeSix γ (weightAt D (scalingDimension ε) g m P.L n l 0))

include room rt he hs hi hg law ctx hd hd₀ in
theorem defect_projected {R M : ℝ} (hf : Initial.BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))
    (q : Track F 0 false) (hq : (q.v 0).val.val = defectMark A g m) (x : R3) :
    atPoint A g m r f hf.compact q.v n l x =
      defectPoint D ((P.L:ℝ)^n) (actual D (scalingDimension ε) g m P.L n l γ f) x /
        ((P.L:ℝ)^3)^n := by
  letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have hprob (q) := (law q).1
  have hc := F.critical
  let c := D.P (scalingDimension ε) 0 1 0
  let V := defectField D (scalingDimension ε) g m c
  let z := (P.L:ℝ)^n • x.ofLp
  let u := Initial.recenter f hf.compact x
  let v := (q.v 0).val
  let k := A.representative v
  have hk : Volume.Input A P.κ {Δ₀} k := rep_input rfl v
  have hkv : values k = v.val := rep_eq v
  have hmark := hkv.trans hq
  have hoff (X) (h : ¬ X ⊆ EndPoint.blocks 1) (φ) : values k X φ = 0 := by
    rw [hmark,defect_support A g m h]
  have heval (φ : Sm) : observable A g m (EndPoint.blocks 1) (values k) φ = (V φ : ℂ) := by
    rw [hmark]
    change bareRead A g m φ (defectMark A g m) = _
    rw [read_defect,bare_variance]
  have hint {f' : Test} (hf' : HasCompactSupport f') (q) :
      Integrable (fun φ => weightAt D (scalingDimension ε) g m P.L n l f' q φ * V φ) (γ q) :=
    (defect_sample P.odd.pos (dim_lower A) hg (law q) hf' m c).1
  have hu := Initial.recenter_test hf x
  have hu' : HasCompactSupport u := hu.bounded.compact
  have ht : Encloses (Initial.boxAt (-x) r) u := hu.encloses hr
  have h₁ := box_inserted_limit hs hi hc hg law hu' (Initial.boxAt_poly P.odd.pos _ _) ht
    hk hoff heval (hint hu')
  have hf₀ : HasCompactSupport (0:Test) := HasCompactSupport.zero
  have ht₀ : Encloses (blocks r) 0 := by simp [Encloses]
  have h₂ := inserted_limit hs hi hc hg law hf₀ ht₀ hk hoff heval (hint hf₀)
  have h₃ := recentered_defect P.odd.pos (dim_lower A) hg law hf.compact x hd c
  have h₄ := recentered_defect P.odd.pos (dim_lower A) hg law hf₀ x hd₀ c
  have hz : Initial.recenter 0 hf₀ x = 0 := by ext; rfl
  rw [hz] at h₄
  have hD : MobileSource.den A g m n l r (-x) u ≠ 0 := by
    have hv := mobile_floor hs hc hg hf hr n l x
    change 1 ≤ _ * |MobileSource.den A g m n l r (-x) u| at hv
    intro h; rw [h,abs_zero,mul_zero] at hv; linarith
  have h₅ := tendsto_nhds_unique h₁ h₃
  have h₆ := tendsto_nhds_unique h₂ h₄
  rw [bare_vacuum room rt he hc hk,hkv] at h₆
  rw [hkv] at h₅
  have hL := zero_lt_one.trans P.L1
  have hpow : ((P.L:ℝ)^n)^3 = ((P.L:ℝ)^3)^n := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [atPoint,projected_quotient room rt he hu' ht ctx q n l hD,defectPoint,hpow,
    mul_div_cancel_left₀ _ (by positivity)]
  exact (congrArg₂ (· - ·) h₅ h₆).trans (centered_difference hd hd₀
    (weightAt_meas D _ _ _ P.odd.pos n l hf.compact)
    (weightAt_meas D _ _ _ P.odd.pos n l hf₀) D _ _ _ _ z)

end
end ConformalPhi4.Limit
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS
open Dynamics FSp
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {f : Test} {n l r : ℕ}
open Dynamics.Frame Dichotomy
variable {C B : ℝ} {U : PairPlan P} {F : Dynamics.Frame A g m C B}
local notation "E" => A.Center 1
local notation "Z₂" => ℝ × ℝ × E
local notation "R₂" => E × Z₂

def SixAt (A : D.Dynamics P ε) (g m : ℝ) :=
  ∀ n l : ℕ, ∀ γ : ℕ → Measure Sm,
    (∀ q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ q)) →
    ∀ f : Test, HasCompactSupport f → DegreeSix γ (weightAt D (scalingDimension ε) g m P.L n l f)

theorem spectral_defect_runs (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)
    (hs : SingleFormula D P ε) (hi : InsertionFormula D P ε) (hg : 0 < g)
    (ctx : F.Context U) (laws : MobileLaws A g m) (reg : RegionSmall P B ε) (h₆ : SixAt A g m) :
    letI := A.centerAdd 1
    letI := A.centerScalar 1
    ∃ S : ℕ → Module.End ℝ (ℝ × ℝ × R₂), ∃ t > (0:ℝ),
    ∃ p : Abstract.Lagged (fun i => F.even (1+i)) S t, ∃ z : Z₂,
    p.drop (0,1,0) = (0,1,0) ∧
    Abstract.EvenColumns S (Wick.rate P.L ε .square) (Wick.rate P.L ε .fourth)
      (evenLoss P B ε) (evenHeight P C B * ε) ∧
    ∀ (γ : ℕ → ℕ → ℕ → Measure Sm),
    (∀ n l q, D.Gaussian (scalingDimension ε) P.L (n+l) q (γ n l q)) →
    ∀ f : Test, HasCompactSupport f →
      Abstract.Runs P.L (scalingDimension ε) false (includeBare (fun j => ‖it S j (p.start z)‖))
        (fun n l x => defectPoint D ((P.L:ℝ)^n)
          (actual D (scalingDimension ε) g m P.L n l (γ n l) f) x / ((P.L:ℝ)^3)^n) := by
  let := A.centerAdd 1
  let := A.centerScalar 1
  obtain ⟨S,t,ht,p,z,hp,hS,q,hq,_,_,hh⟩ := ctx.defect_spectral laws reg (mobile_floor hs F.critical hg)
  refine ⟨S,t,ht,p,z,hp,hS,fun γ law f hf => ?_⟩
  obtain ⟨R,M,hf'⟩ := Initial.boundedTest_of_compact hf
  obtain ⟨r,hr⟩ := exists_nat_gt (R+2)
  have h := hh f hf' r hr.le
  have heq := funext fun n => funext fun l => funext fun x =>
    defect_projected room rt he hs hi hg (law n l) ctx (h₆ n l _ (law n l) f hf)
      (h₆ n l _ (law n l) 0 HasCompactSupport.zero) hf' hr.le q hq x
  rwa [heq] at h

end
end ConformalPhi4.Limit
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Flow.FC.DCutoff
open BMS Volume Dynamics
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}

def ResponseReady (D : DCutoff) (N : NoiseBasis ρ) : OrbitConditions D N :=
  fun {P ε} A g m => MarkRoom A ∧ TerminalRoom A ∧ P.A*ε ≤ P.cL ∧
    Limit.SingleFormula D P ε ∧ Limit.InsertionFormula D P ε ∧ Limit.SixAt A g m

theorem prepared_of_boosted (D : DCutoff) (h₁ : Boosted P 27) (h₂ : Boosted P 81) :
    D.Prepared P (ResponseReady D N) := by
  have h := limit_input h₁ h₂ D
  letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
  filter_upwards [h.single,h.insertion,h.degreeSix,markRoom_eventually h₁ h₂ D,
    terminal_eventually h₁ D,mobile_laws_eventually h₁ h₂ D,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos P.clp P.Ap))]
      with ε hs hi h₆ hm ht hw he
  intro A g m hc hg
  have he' : P.A*ε ≤ P.cL := by rw [mul_comm]; exact (le_div_iff₀ P.Ap).mp (le_of_lt he)
  exact ⟨hw A g m hc,Limit.mobile_floor hs hc hg,hm A,ht A,he',hs,hi,h₆ A g m hc hg⟩

theorem spectralPlans_of_BMS (H : BMSEstimates) (D : DCutoff) (N : NoiseBasis ρ) :
    ∃ K > 0, ∃ K₂ > 0, D.SpectralPlans N K K₂ (ResponseReady D N) := by
  obtain ⟨K,hK,K₂,h₂,_,_,κ,κ',c,A,G,Gh,h⟩ := shared_plans 10 H N
  refine ⟨K,hK,K₂,h₂,κ,κ',c,A,G,Gh,?_⟩
  filter_upwards [h] with L hL ho
  obtain ⟨P,hP,ha,hb,hc,hd,he,hf,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_⟩ := hL ho
  exact ⟨P,hP,ha,hb,hc,hd,he,hf,h₀,h₁,h₂,h₃,h₄,h₅,h₆,compared_of_boosted D h₇ h₈,
    prepared_of_boosted D h₇ h₈⟩

theorem spectralFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ J > (0:ℝ),
    ∃ κ κ' c A G Gh : ℝ, ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧ P.G = G ∧ P.Gh = Gh ∧
        LocalSteps D P K K₂ J ∧ Wide P ∧ LargeScalar P ∧ MarkInput D P J ∧
          Frame.margin P ∧ PointWide P ∧ SpectralFamily D P K K₂ J (ResponseReady D N) := by
  obtain ⟨ρ,N,h⟩ := uniform hD
  obtain ⟨K,hK,K₂,h₂,hp⟩ := spectralPlans_of_BMS H D N
  exact ⟨ρ,N,K,hK,K₂,h₂,spectral_of_plans h hK h₂ hp⟩

end ConformalPhi4.Flow.FC.DCutoff
