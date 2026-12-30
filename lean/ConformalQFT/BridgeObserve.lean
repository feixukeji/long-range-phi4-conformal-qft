import ConformalQFT.BridgeMarch

/-! Simultaneous propagation of the numerator and denominator of a
finite-volume Laplace transform. The deterministic shift and the
Gaussian factor are applied only at the initial observation scale. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (shrink down wrap Cylinder)
open DCutoff (periodicSet)
open FluctuationLaw (smearSource)
open Mesh.Quotient (PairData source)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local instance high] siteEq
attribute [local irreducible] Dg Volume.fibreLoss RG.Shell.step

def factor (f : Test) (H : Sm) := Real.exp ((∫ x, f x * DCutoff.eval H x)/2)
def smear (f : Test) := smearSource (f ∘ DCutoff.euclid)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε b m T M R : ℝ} (A : D.Dynamics P ε) [NeZero P.L] {n i a : ℕ} [NeZero a]
    {C U H : Sm} {y : A.S.rg.Point} {K : Family} {B : Finset Blk} {f : Test}

def Observation (b m : ℝ) (C : Sm) (n : ℕ) (f : Test) (H : Sm)
    (i : ℕ) (y : A.S.rg.Point) (U : Sm) (K : Family) (a : ℕ) [NeZero a] (p : PairData a) :=
  let W := weighted P.L ε n b m ((C:E3 → ℝ) 0) f
  let F := bare b m ((C:E3 → ℝ) 0)
  let j := source P.L ε (smear f) i
  Volume.CompactPath (bandOf P.L ε (n+i) C U) ∧
    ∃ (γ : Measure Sm) (z : ℂ), BandLaw P.L ε (n+i) C U a γ ∧ z ≠ 0 ∧
    ∀ φ ∈ periodicSet a,
      (∫ ζ, F (a*P.L^(n+i)) (shrink A (n+i) φ+ζ) ∂γ) =
        z * gas A y ((U:E3 → ℝ) 0) (K a) φ ∧
      (∫ ζ, W (a*P.L^(n+i)) (shrink A (n+i) φ+ζ) ∂γ) =
        (factor f H:ℂ) * z * value A y ((U:E3 → ℝ) 0) (K a) j p φ

lemma observe_start (hb : 0 < b) (h : Prefix A b m C n y U K)
    (hf : HasCompactSupport f) (hH : Volume.Confined B H)
    (he : ∀ x, DCutoff.eval H x = shiftBy P.L ε n C U f x) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], Observation A b m C n f H 0 y U K a
      (0,seed A y ((U:E3 → ℝ) 0) (K a) B (wrapped hH a)) := by
  have ht := Periodic.tilt P.odd.pos h.2.1 hf hH.compact he
  filter_upwards [eventually_ge_atTop 29,ht] with a ha ht _
  obtain ⟨γ,z,hγ,hz,hg⟩ := h.2.2 a ha
  refine ⟨h.2.1,γ,z,hγ,hz,fun φ hp => ⟨hg _ hp,?_⟩⟩
  let F := bare b m ((C:E3 → ℝ) 0) (a*P.L^n)
  let G := fun ζ => F (shrink A n φ+ζ)
  let c := Mesh.Quotient.exponent (smear f) φ
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have heq (ζ : Sm) :
      weighted P.L ε n b m ((C:E3 → ℝ) 0) f (a*P.L^n) (shrink A n φ + ζ) =
        c * ((Real.exp (sourceAt P.L ε n f ζ):ℂ) * G ζ) := by
    have ha' : sourceAt P.L ε n f (shrink A n φ+ζ) = smear f φ + sourceAt P.L ε n f ζ :=
      Volume.front_smear A n hf φ ζ
    rw [weighted,ha',Real.exp_add,Complex.ofReal_mul,mul_assoc]; rfl
  have hi := weighted_int hb hf hγ n m ((C:E3 → ℝ) 0) (shrink A n φ)
  simp_rw [heq] at hi
  have hu := (ht hγ).2 G ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) _).mp hi)
  have h' (ζ : Sm) : G (ζ + scaleBy P.L ε n (wrap a hH.compact)) =
      F (shrink A n (φ+wrap a hH.compact)+ζ) := by
    unfold G
    rw [map_add,add_assoc,add_comm ζ]; rfl
  have hs : φ+wrap a hH.compact ∈ periodicSet a := fun x z =>
    congrArg₂ (· + ·) (hp x z) (Volume.wrap_periodic hH.compact x z)
  dsimp only [Nat.add_zero,source,value,zero_mul,zero_add]
  simp_rw [heq]
  rw [integral_const_mul,hu.2]
  simp_rw [h']
  unfold F
  rw [hg _ hs,seed_split A y (h.1 a ha).1.1 hH]
  unfold factor c
  ring

attribute [local irreducible] gas value transfer weighted bare vac law
lemma append_observation (hb : 0 < b) (J : A.S.rg.Shell)
    (hl : GoodLaw A J a (law A J a)) (hy : A.S.rg.size y ≤ 1/4)
    (hk : valid A y J.D.C K) (ha : 29 ≤ a) (hf : HasCompactSupport f)
    {p : PairData (a*P.L)} {q : PairData a}
    (ho : Observation A b m C n f H i y J.D.C K (a*P.L) p)
    (hval : ∀ φ ∈ periodicSet a,
      (∫ ζ, value A y (J.D.cov.C 0) (K (a*P.L)) (source P.L ε (smear f) i) p
        (down P.L ε φ+ζ) ∂law A J a) =
      vac A J y a * value A (J.flow.f y) (J.D.cov.Cp 0) (advance A J y K a)
        (source P.L ε (smear f) i ∘ down P.L ε) q φ) :
    Observation A b m C n f H (i+1) (J.flow.f y) J.D.Cp (advance A J y K) a q := by
  obtain ⟨hc,γ,z,hγ,hz,hF⟩ := ho
  have hc' : Volume.CompactPath (bandOf P.L ε 1 J.D.C J.D.Cp) := by
    rw [band_one A J]; exact compact_kernel _
  have ht := append_law A J hc hγ hl.1
  have := ht.1
  unfold Observation
  simp only [← Nat.add_assoc]
  refine ⟨compact_add P.odd.pos hc hc',_,z*vac A J y a,ht,mul_ne_zero hz (vac_ne A J y),?_⟩
  intro φ hφ
  have hg := (gas_step A J y hl ha (hy.trans (by norm_num))
    (hk _ (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))).1 hφ).2
  have hη : ∀ᵐ η ∂law A J a, down P.L ε φ+η ∈ periodicSet (↑(a*P.L):ℝ) := by
    filter_upwards [hl.1.2.2.2.2] with η hη
    rw [← Nat.cast_mul] at hη
    exact Volume.down_add_periodic hφ hη ε
  constructor
  · rw [advance_integral A J hl hγ _ φ (bare_int _ hb _ _ _ _),mul_assoc z]
    unfold advance
    rw [← hg,← integral_const_mul]
    exact integral_congr_ae (hη.mono fun _ h' => (hF _ h').1)
  rw [advance_integral A J hl hγ _ φ (weighted_int hb hf ht _ _ _ _),← mul_assoc _ z,mul_assoc
    ((factor f H:ℂ)*z)]
  rw [source,← hval φ hφ,← integral_const_mul]
  exact integral_congr_ae (hη.mono fun _ h' => (hF _ h').2)

lemma observe_next (h : Estimates A T) (hb : 0 < b)
    (J J' : A.S.rg.Shell) (he : J.D.Cp = J'.D.C)
    (hy : A.S.rg.size y ≤ 1/4) (hy' : A.S.rg.size (J.flow.f y) ≤ 1/4)
    (hk : valid A y J.D.C K) (ha : 29 ≤ a)
    (hd : IsPoly P.L 0 B) (hf : HasCompactSupport f) (hj : Volume.Located B (f ∘ DCutoff.euclid))
    (hM : 0 < M) (hm : Volume.mass (f ∘ DCutoff.euclid) ≤ M)
    (hr : 0 < R) {p : PairData (a*P.L)} (hp : Tracked A B T M R i p)
    (ho : Observation A b m C n f H i y J.D.C K (a*P.L) p) :
    let q := transfer A J y (law A J a) (K (a*P.L)) (Volume.regionAt P.L B i)
      (source P.L ε (smear f) i) p
    Tracked A B T M R (i+1) q ∧ ‖q.1-p.1‖ ≤ (bound P B T M R i).2 ∧
      Observation A b m C n f H (i+1) (J.flow.f y) J.D.Cp (advance A J y K) a q := by
  intro q
  have hl := law_good A J h.2.2.2.1 (by omega : 3 ≤ a)
  have hp' := progress A h J J' he y hy hy' hk ha hd hj hM hm hr i hp
  exact ⟨hp'.1,hp'.2.1,append_observation A hb J hl hy hk ha hf ho hp'.2.2⟩

end
end ConformalQFT.Lattice.Bridge
