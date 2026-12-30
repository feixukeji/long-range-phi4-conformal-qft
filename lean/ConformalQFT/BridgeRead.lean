import ConformalQFT.BridgePrefix

/-! Finite-volume observations. The weighted and unweighted integrals
are taken on precisely the same band, with the same bare covariance. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Cylinder shrink)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option Elab.async false

def weighted (L : ℕ) (ε : ℝ) (n : ℕ) (b m c : ℝ) (f : Test) : Cylinder :=
  fun a _ φ => (Real.exp (sourceAt L ε n f φ):ℂ) * bare b m c a φ

def ratio (L : ℕ) [NeZero L] (ε : ℝ) (n l : ℕ) (b m : ℝ) (C : Sm) (f : Test)
    (a : ℕ) [NeZero a] (γ : Measure Sm) :=
  (∫ ζ, weighted L ε n b m ((C:E3 → ℝ) 0) f (a*L^l) ζ ∂γ) /
    ∫ ζ, bare b m ((C:E3 → ℝ) 0) (a*L^l) ζ ∂γ

def Near (L : ℕ) [NeZero L] (ε : ℝ) (n l : ℕ) (b m : ℝ) (C U : Sm)
    (f : Test) (z : ℂ) (d : ℝ) :=
  ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∃ γ, BandLaw L ε l C U a γ ∧
    ‖ratio L ε n l b m C f a γ - z‖ ≤ d

lemma Near.compare {L : ℕ} [NeZero L] {ε b m d e : ℝ} {n l : ℕ} {C U : Sm}
    {f : Test} {z w : ℂ} (h : Near L ε n l b m C U f z d)
    (h' : Near L ε n l b m C U f w e) : ‖z-w‖ ≤ d+e := by
  obtain ⟨a,ha,h₁,h₂⟩ := ((eventually_gt_atTop 0).and (h.and h')).exists
  let _ : NeZero a := ⟨ha.ne'⟩
  obtain ⟨γ,hγ,hz⟩ := h₁
  obtain ⟨μ,hμ,hw⟩ := h₂
  rw [Periodic.unique hμ hγ] at hw
  rw [norm_sub_rev] at hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hz hw)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε b m c : ℝ} (A : D.Dynamics P ε) [NeZero P.L] {n l : ℕ}
    {C V : Sm} {γ : Measure Sm} {a : ℕ} [NeZero a] {f : Test}

lemma weighted_int (hb : 0 < b) (hf : HasCompactSupport f)
    (hg : BandLaw P.L ε l C V a γ) (n : ℕ) (m c : ℝ) (u : Sm) :
    Integrable (fun ζ => weighted P.L ε n b m c f (a*P.L^l) (u+ζ)) γ := by
  have := hg.1
  let j := Volume.bareSource ((P.L:ℝ)^n) (dim ε) f
  have hj := Volume.bareSource_BC (Mix.dilation_pos P.odd.pos n) (dim ε) hf
  obtain ⟨hs,hz⟩ := Periodic.centered hg |>.source hj
  obtain ⟨hi,_⟩ := Volume.exp_one hs hz
  have hadd (ζ : Sm) : sourceAt P.L ε n f (u+ζ) =
      sourceAt P.L ε n f u + sourceAt P.L ε n f ζ := by
    change (∫ x, j x * ((u:E3 → ℝ) x + (ζ:E3 → ℝ) x)) = _
    simp_rw [mul_add]
    exact integral_add (hj.mul_cont (sm_cont u)).integrable (hj.mul_cont (sm_cont ζ)).integrable
  obtain ⟨M,hM⟩ := bare_bound (a*P.L^l) hb m c
  have hm : Measurable fun ζ => weighted P.L ε n b m c f (a*P.L^l) (u+ζ) :=
    ((FluctuationLaw.smearSource_measurable hj).exp.complex_ofReal.mul
      (bare_meas (a*P.L^l) b m c)).comp (measurable_const.add measurable_id)
  refine ((hi.const_mul (Real.exp (sourceAt P.L ε n f u))).mul_const M).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
  rw [weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le).trans_eq ?_
  rw [hadd,Real.exp_add]
  rfl

def Front (C V : Sm) (l : ℕ) (F G : Cylinder) (z : ℕ → ℂ) :=
  ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∃ γ, BandLaw P.L ε l C V a γ ∧
    ∀ φ ∈ DCutoff.periodicSet a,
      (∫ ζ, F (a*P.L^l) (shrink A l φ+ζ) ∂γ) = z a * G a φ

lemma advance_integral (J : A.S.rg.Shell) (hl : GoodLaw A J a (law A J a))
    (hγ : BandLaw P.L ε l C J.D.C (a*P.L) γ) (F : Cylinder) (φ : Sm)
    (hi : Integrable (fun ζ => F (a*P.L^(l+1)) (shrink A (l+1) φ+ζ))
      (combine P.L ε l γ (law A J a))) :
    (∫ ζ, F (a*P.L^(l+1)) (shrink A (l+1) φ+ζ) ∂combine P.L ε l γ (law A J a)) =
      ∫ η, ∫ ζ, F (a*P.L*P.L^l) (shrink A l (Volume.down P.L ε φ+η)+ζ) ∂γ ∂law A J a := by
  have := hl.1.1
  have := hγ.1
  let Y := fun ζ => F (a*P.L^(l+1)) (shrink A (l+1) φ+ζ)
  let μ := law A J a
  have hm := Volume.blend_measurable P.L l (dim ε)
  have hi₁ : Integrable Y ((μ.prod γ).map (Volume.blend P.L l (dim ε))) := hi
  have hi₂ : Integrable (fun p => Y (Volume.blend P.L l (dim ε) p)) (μ.prod γ) :=
    hi₁.comp_measurable hm
  change (∫ ζ, Y ζ ∂(μ.prod γ).map (Volume.blend P.L l (dim ε))) = _
  rw [integral_map hm.aemeasurable hi₁.aestronglyMeasurable,integral_prod _ hi₂]
  have hc {s t : ℕ} [NeZero s] [NeZero t] (h : s = t) : F s = F t := by subst t; rfl
  have he := hc (show a*P.L^(l+1) = a*P.L*P.L^l by rw [pow_succ',mul_assoc])
  refine integral_congr_ae (ae_of_all _ fun η => integral_congr_ae (ae_of_all _ fun ζ => ?_))
  change F (a*P.L^(l+1)) (shrink A (l+1) φ+(shrink A l η+ζ)) = _
  rw [shrink_end,map_add,← add_assoc,he]

end
end ConformalQFT.Lattice.Bridge
