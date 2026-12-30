import ConformalPhi4.WardBlockStationary

/-! Covariance of both the source and the periodized displacement, with the vacuum subtraction kept fixed. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp FluctuationLaw
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
local instance (priority := high) rotSourceEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L] {φ ψ : Sm} {t : Grid}

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  [NeZero P.L]
open scoped ComplexConjugate
open Initial (recenter recenter_apply)
variable {f : Limit.Test} {q l : ℕ} {G Z G' Z' : Sm → ℂ}

omit [NeZero P.L] in
lemma shifted_wrap (A : D.Dynamics P ε) (hf : HasCompactSupport f) (n : ℕ) (x : R3)
    (h : CompactPath (Initial.offset A n f))
    (h' : CompactPath (Initial.offset A n (recenter f hf x))) (a : ℕ) [NeZero a] :
    shiftSmooth x.ofLp (wrap a h') = wrap a h := by
  have he (v : E3) : (Initial.offset A n (recenter f hf x) : E3 → ℝ) v =
      (Initial.offset A n f : E3 → ℝ) (v + x.ofLp) := by
    rw [Initial.H_shift D (Initial.dim_lower A) P.L1.le n _ v,
      Initial.H_shift D (Initial.dim_lower A) P.L1.le n f,
      ← integral_add_right_eq_self
        (fun y => D.P (scalingDimension ε) 1 ((P.L:ℝ)^n) (euclid (v+x.ofLp) - y) * f y) x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [map_add euclid,show euclid x.ofLp = x from rfl,add_sub_add_right_eq_sub]; rfl
  ext v
  rw [shiftSmooth_apply]
  change (∑' z : DCutoff.Grid, (Initial.offset A n (recenter f hf x):E3 → ℝ)
    (v-x.ofLp + DCutoff.move a z)) =
    ∑' z : DCutoff.Grid, (Initial.offset A n f:E3 → ℝ) (v + DCutoff.move a z)
  exact tsum_congr fun z => by rw [he,sub_add_eq_add_sub,sub_add_cancel]

lemma shifted_smear (hf : HasCompactSupport f) (x : R3) (φ : Sm) :
    smearSource (f ∘ euclid) (shiftSmooth x.ofLp φ) =
      smearSource (recenter f hf x ∘ euclid) φ := by
  unfold smearSource
  conv_lhs => rw [← integral_add_right_eq_self _ x.ofLp]
  exact integral_congr_ae (ae_of_all _ fun y => by
    simp only [Function.comp_apply,shiftSmooth_apply,add_sub_cancel_right,recenter_apply,
      map_add euclid]; rfl)

omit [NeZero P.L] in
lemma Covaries.dress (A : D.Dynamics P ε) (hf : HasCompactSupport f) (n : ℕ) (x : R3)
    (h : CompactPath (Initial.offset A n f))
    (h' : CompactPath (Initial.offset A n (recenter f hf x)))
    (he : Covaries a x.ofLp G G') :
    Covaries a x.ofLp (dressed h (f ∘ euclid) a G)
      (dressed h' (recenter f hf x ∘ euclid) a G') := by
  intro φ hp
  have hh : φ+wrap a h' ∈ periodicSet a :=
    fun y z => congrArg₂ (· + ·) (hp y z) (wrap_periodic h' y z)
  rw [dressed,dressed,shifted_smear hf x,← shifted_wrap A hf n x h h',
    ← shift_add,he _ hh]

lemma centered_covariant (A : D.Dynamics P ε) (hf : HasCompactSupport f)
    (n : ℕ) (x : R3) (h : CompactPath (Initial.offset A n f))
    (h' : CompactPath (Initial.offset A n (recenter f hf x)))
    (hZ : Covaries (sideAt P.L q l) x.ofLp Z Z')
    (hG : Covaries (sideAt P.L q l) x.ofLp G G') :
    centeredRead A q l h (f ∘ euclid) Z G =
      centeredRead A q l h' (recenter f hf x ∘ euclid) Z' G' := by
  dsimp only [centeredRead]
  rw [hZ.run_eq A q l,hG.run_eq A q l,(hZ.dress A hf n x h h').run_eq A q l,
    (hG.dress A hf n x h h').run_eq A q l]

omit [NeZero P.L] in
lemma run_real (A : D.Dynamics P ε) (q l : ℕ) (hr : ∀ ψ, conj (G ψ) = G ψ) :
    conj (run A q l G) = run A q l G := by
  induction l generalizing G with
  | zero => exact hr 0
  | succ l ih =>
    exact ih (G := integrate P.L (scalingDimension ε) (shells A q l) G)
      (fun _ => real_integral (fun _ => hr _))

lemma density_real (hc : A.Critical g m) (n : ℕ) (φ : Sm) :
    conj (density₀ a A g m n φ) = density₀ a A g m n φ := by
  simp only [density₀,Z,gasOn,siteWeight,bare,atField,map_sum,map_prod,map_mul,
    Complex.conj_ofReal,torusK_real hc]

lemma after_real (hc : A.Critical g m) (n l q : ℕ) {H : Sm}
    (h : CompactPath H) (j : E3 → ℝ) :
    conj (after A g m n l h j (bulkF A g m n) q) =
      after A g m n l h j (bulkF A g m n) q := by
  dsimp only [after,bulkF]
  rw [map_div₀,run_real A q l (density_real hc n),run_real A q l]
  intro ψ
  rw [dressed,map_mul,← Complex.exp_conj,Complex.conj_ofReal,density_real hc]

lemma read_value {u v b : ℂ} (hb : b.re ≠ 0) (hr : conj b = b) :
    ((u - b*v)/(b.re:ℂ)).re = u.re/b.re - v.re := by
  have hz := Complex.conj_eq_iff_im.mp hr
  rw [Complex.div_ofReal_re,Complex.sub_re,Complex.mul_re,hz,zero_mul,sub_zero,
    sub_div,mul_div_cancel_left₀ _ hb]

lemma centered_value (hc : A.Critical g m) (n l q : ℕ) {H : Sm}
    (h : CompactPath H) (j : E3 → ℝ) (w : Sequence)
    (hb : (after A g m n l h j (bulkF A g m n) q).re ≠ 0) :
    (centeredRead A q l h j (density₀ (sideAt P.L q l) A g m n)
      (density₁ (sideAt P.L q l) A g m n 0 (w (sideAt P.L q l)))).re =
      (after A g m n l h j (insertF A g m n w) q).re /
        (after A g m n l h j (bulkF A g m n) q).re -
          Limit.vacuumTerm A g m n l w q :=
  read_value hb (after_real hc n l q h j)

end
end ConformalPhi4.Volume
