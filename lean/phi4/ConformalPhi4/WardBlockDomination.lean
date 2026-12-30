import ConformalPhi4.WardBlockTight

/-! Uniform integrability of every translated root sum at fixed cutoff depth. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {f : Test}
variable [NeZero P.L] (d : WardCase F U ν) (hf : HasCompactSupport f)
open MobileSource

include d hf in
theorem WardCase.den_lower (n l : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q in atTop,
      c ≤ |payoffDen A g m n l (blocks (chooseBox f hf).r)
        (fixed_offset hf A n).compact (f ∘ euclid) q| := by
  let S := blocks (chooseBox f hf).r
  let H := Initial.offset A n f
  have hs := blocks_poly P.odd.pos (chooseBox f hf).r
  have h := fixed_offset hf A n
  have hj := Encloses.located (source_box f hf) hf
  obtain ⟨room,rt,he,hsingle,_⟩ := d.ready
  let r := (terminal A g m (n+l) (run A g m n S f H l)).re
  have hv : 1 ≤ Real.exp (variance D (scalingDimension ε) P.L n l f / 2) * r := by
    choose u hu using fun q => D.exists_cut (scalingDimension ε) P.odd.pos d.positive m n l q
    exact vol_jensen P.odd.pos d.positive hu hf (hsingle A g m d.positive F.critical n l f hf S hs
      (source_box f hf) H (Initial.H_shift D (Initial.dim_lower A) P.L1.le n f) u hu)
  have hr : 0 < r := pos_of_mul_pos_right (zero_lt_one.trans_le hv) (Real.exp_pos _).le
  have ht := single_payoff room rt he F.critical n l
    ((unit_before room.toRoom F.critical n hs).shift h hs.2) hj
  refine ⟨r/2,by positivity,?_⟩
  have hlim : Tendsto (payoffDen A g m n l S h.compact (f ∘ euclid)) atTop (𝓝 r) :=
    (Complex.continuous_re.tendsto _).comp ht
  filter_upwards [hlim.eventually_const_le (show r/2 < r by linarith)] with q hq
  exact hq.trans (le_abs_self _)

def readSite (A : D.Dynamics P ε) (g m : ℝ) (hf : HasCompactSupport f)
    (k i l : ℕ) (x : A.Tangent) (w : Volume.Sequence) (q : ℕ) :=
  siteRead A g m q l k i (fixed_offset hf A (k+i)).compact (f ∘ euclid) x w

abbrev sitePeriod (P : Plan N) (i l q : ℕ) := longSide P.L (sideAt P.L q l) i

lemma side_limit (P : Plan N) (i l : ℕ) : Tendsto (sitePeriod P i l) atTop atTop :=
  tendsto_atTop_mono (fun q => (Nat.le_add_right q 3).trans
    ((sideAt_ge P.odd.pos q l).trans (longSide_ge P _ i))) tendsto_id

include d in
theorem WardCase.root_prices {k : ℕ} {x : A.Tangent} (hx : ‖x‖ ≤ 1/10)
    {w : Volume.Sequence} (hw : DerivativeLift A g m k x w) :
    ∃ b : ℝ, ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ y : Site a,
      NormBound A P.κ (torusDerivative A g m k (sectionCell y) x w a) b := by
  obtain ⟨b,hb⟩ := hw.2
  let e := unitPrice ((P.L:ℝ)^5) (1/54) 1
  refine ⟨e+e+b,?_⟩
  filter_upwards [hb,eventually_ge_atTop 29] with a h ha _ y
  have h₁ := pinned_norm (F.critical.dotCell_good F.small hx k (y := sectionCell y) rfl)
    rfl F.critical d.ready.1.toRoom ha k
  have h₂ := pinned_norm (good_empty A (sectionCell y)) rfl F.critical d.ready.1.toRoom ha k
  exact (h₁.minus h₂).plus (weightedRoot_bound h (sectionCell y))

include d hf in
theorem WardCase.uniform_site (k i l : ℕ) (x : A.Tangent)
    (hx : ‖x‖ ≤ 1/10) (w : Volume.Sequence) (hw : DerivativeLift A g m k x w) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ q in atTop, ∀ y : Site (longSide P.L (sideAt P.L q l) i),
      2^shellIndex _ ((2*P.L)^(l+i)) y * ‖readSite A g m hf k i l x w q y‖ ≤ b := by
  obtain ⟨c,hc,hd⟩ := d.den_lower hf (k+i) l
  obtain ⟨b,hb⟩ := d.root_prices hx hw
  have hs := blocks_poly P.odd.pos (chooseBox f hf).r
  have h := fixed_offset hf A (k+i)
  have hj := Encloses.located (source_box f hf) hf
  obtain ⟨room,rt,he,_⟩ := d.ready
  let Z := postBound A l (blocks (chooseBox f hf).r) (Initial.offset A (k+i) f)
    (f ∘ euclid) (freeBudget A i b)
  have hz : Volume.block 0 0 ∈ blocks (chooseBox f hf).r := mem_blocks.mpr fun _ => by simp
  have ha := read_decay F.critical room rt he hs h hj (k+i) l hz (freeBudget A i b)
  refine ⟨|Z| / c,by positivity,?_⟩
  filter_upwards [hd,ha,(side_limit P i l).eventually hb,eventually_ge_atTop 26]
    with q hd' ha' hb' hq y
  let a := sideAt P.L q l
  have hq' := (show 29 ≤ q+3 by omega).trans (sideAt_ge P.odd.pos q l)
  have ht := torusDerivative_carries (a := longSide P.L a i) A g m k (sectionCell y) x w _ (mem_singleton_self _)
  rw [section_residue] at ht
  have hu := cascade_cost (i := i) F.critical hq' room he k (hb' y) ht
  have he : residue a (Volume.block 0 0) = 0 := by ext; simp [residue,Volume.block,reduce]
  have hspan := shellIndex_spans (q := q) P.odd l i y
  have hspan' : Spans (lastSite P.L q l (residue a (Volume.block 0 0)))
      (lastSite P.L q l (upSite P.L a i y)) (shellIndex _ ((2*P.L)^(l+i)) y) := by
    rw [he,last_origin]; exact hspan
  have hh := ha' _ _ hu.1 hu.2 _ hspan'
  refine le_trans ?_ (hh.trans ((div_le_div_of_nonneg_right (le_abs_self Z) (abs_nonneg _)).trans
    (div_le_div_of_nonneg_left (abs_nonneg Z) hc hd')))
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)

end
end ConformalPhi4.Limit
