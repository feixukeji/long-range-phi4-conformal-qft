import ConformalQFT.WightmanInterpolate

/-! Products of bounded slab insertions parameterized by the free
translation gaps. On the Wick slice these are exactly the vectors
of translated, clipped Euclidean tests. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1300000
abbrev Sites (n : ℕ) := Fin n → R3
abbrev Tests (n : ℕ) := Fin n → Test
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Word → H} {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {r : ℝ} {n : ℕ}

def Localized (r : ℝ) (f : Tests n) := ∀ i, Inside (Metric.ball (0:R3) r) (f i)

def placeTest (a : R3) (f : Test) := move (shift a) f
def placed (x : Sites n) (f : Tests n) : List Test := List.ofFn (fun i => placeTest (x i) (f i))

lemma place_apply (a : R3) (f : Test) (x : R3) : placeTest a f x = f (x-a) := by
  rw [placeTest,move_apply,shift_symm]

lemma carry_placed (a : R3) (x : Sites n) (f : Tests n) :
    carry (shift a) (placed x f) = placed (fun i => a+x i) f := by
  simp only [carry,placed,List.map_ofFn,Function.comp_def,placeTest,move_comp,shift_shift]

lemma place_slab {f : Test} (h : Inside (Metric.ball (0:R3) r) f) :
    supported (slab (((2*r) • e₀) 0)) [placeTest (r • e₀) f] := by
  change supported _ (carry (shift (r • e₀)) [f])
  have hs : supported (Metric.ball (0:R3) r) [f] := by simpa [supported]
  refine carry_inside hs fun g hg x hx => ?_
  have ht := (PiLp.norm_apply_le x 0).trans_lt (mem_ball_zero_iff.mp ((hs g hg).2 hx))
  rw [Real.norm_eq_abs,abs_lt] at ht
  simp only [slab,mem_ofPred,shift_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,e₀_time]
  constructor <;> linarith [ht.1,ht.2]

def locations (r : ℝ) : {n : ℕ} → Sites n → Sites n
  | 0,_ => Fin.elim0
  | _+1,x => Fin.cons (x 0 + r • e₀)
      (fun i => x 0 + ((2*r) • e₀ + locations r (Fin.tail x) i))

lemma locations_cons (r : ℝ) (x : Sites (n+1)) (f : Tests (n+1)) :
    placed (locations r x) f =
      carry (shift (x 0)) ([placeTest (r • e₀) (f 0)] ++
        carry (shift ((2*r) • e₀)) (placed (locations r (Fin.tail x)) (Fin.tail f))) := by
  rw [carry_append,carry_placed,carry_placed]
  simp only [placed,locations,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,carry,List.map_cons,
    List.map_nil,List.cons_append,List.nil_append,placeTest,move_comp,shift_shift,Fin.tail]

lemma support_locations (hr : 0 < r) {f : Tests n} (hf : Localized r f)
    {x : Sites n} (hx : positiveTimes x) :
    supported timePlane.side (placed (locations r x) f) := by
  induction n with
  | zero => simp [placed,supported]
  | succ n ih =>
    rw [locations_cons]
    refine shift_side (hx 0).le (support_append (slab_left (place_slab (hf 0)))
      (shift_side (by simp; positivity) (ih (fun i => hf i.succ) (fun i => hx i.succ))))

def insertOp (V : Word → H) (r : ℝ) (f : Test) :=
  transfer V ((2*r) • e₀) [placeTest (r • e₀) f]

def chain (V : Word → H) (r : ℝ) : {n : ℕ} → Tests n → Points n → H
  | 0,_,_ => V emptyWord
  | _+1,f,z => evolve V (z 0) (insertOp V r (f 0) (chain V r (Fin.tail f) (Fin.tail z)))

lemma chain_real (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (hr : 0 < r) {f : Tests n} (hf : Localized r f)
    {x : Sites n} (hx : positiveTimes x) :
    chain V r f (wick ∘ x) = vec V (placed (locations r x) f) := by
  induction n with
  | zero => simp [placed,chain]
  | succ n ih =>
    have h₁ : positiveTimes (Fin.tail x) := fun i => hx i.succ
    have h₂ : Localized r (Fin.tail f) := fun i => hf i.succ
    have hh : 0 ≤ ((2*r) • e₀) 0 := by simp; positivity
    have hs := support_locations hr h₂ h₁
    have ha := place_slab (hf 0)
    rw [chain,Function.comp_apply,evolve_wick hi hc hv (hx 0).le,
      show Fin.tail (wick ∘ x) = wick ∘ Fin.tail x from rfl,ih h₂ h₁,insertOp,
      transfer_vec hi hv hh ha hs,trans_vec hi hv (hx 0).le
        (support_append (slab_left ha) (shift_side hh hs)),locations_cons]

lemma chain_norm (hv : RealizesWords ν V) (r : ℝ) (f : Tests n) (z : Points n) :
    ‖chain V r f z‖ ≤ 1 := by
  induction n with
  | zero => exact hv.bound _
  | succ n ih =>
    rw [chain]
    refine ((evolve V _).le_opNorm _).trans (mul_le_one₀ (evolve_norm ..) (norm_nonneg _) ?_)
    exact ((insertOp V _ _).le_opNorm _).trans
      (mul_le_one₀ (transfer_norm ..) (norm_nonneg _) (ih _ _))

lemma chain_analytic (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (r : ℝ) (f : Tests n) :
    AnalyticOnNhd ℂ (chain V r f) (gaps n) := by
  induction n with
  | zero => exact analyticOnNhd_const
  | succ n ih =>
    intro z hz
    have ht : AnalyticAt ℂ (Fin.tail : Points (n+1) → Points n) z := by
      refine analyticAt_pi_iff.mpr fun i => ?_
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => TubePoint) i.succ).analyticAt z
    have h₀ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => TubePoint) 0).analyticAt z
    have h₁ := (ih (Fin.tail f) (Fin.tail z) (fun i => hz i.succ)).comp ht
    exact evolve_analytic hi hc hv h₀ ((insertOp V r (f 0)).analyticAt _ |>.comp h₁) (hz 0)

def scaledTests (M : ℝ) (f : Tests n) : Tests n := fun i => M⁻¹ • f i

lemma localized_scaled {f : Tests n} (hf : Localized r f) (M : ℝ) :
    Localized r (scaledTests M f) := by
  intro i
  have hs : tsupport (scaledTests M f i) ⊆ tsupport (f i) := by
    refine closure_mono fun x hx => ?_
    change (M⁻¹ • f i) x ≠ 0 at hx
    exact fun h => hx (by simp [show f i x = 0 from h])
  exact ⟨(show IsCompact (tsupport (f i)) from (hf i).1).of_isClosed_subset
    (isClosed_tsupport _) hs,hs.trans (hf i).2⟩

def truncated (V : Word → H) (r M : ℝ) (f : Tests n) (z : Points n) :=
  (M:ℂ)^n • chain V r (scaledTests M f) z

lemma truncated_norm (hv : RealizesWords ν V) (r : ℝ) {M : ℝ} (hm : 0 ≤ M)
    (f : Tests n) (z : Points n) : ‖truncated V r M f z‖ ≤ M^n := by
  rw [truncated,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hm]
  exact mul_le_of_le_one_right (by positivity) (chain_norm hv r _ _)

lemma truncated_analytic (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (r M : ℝ) (f : Tests n) :
    AnalyticOnNhd ℂ (truncated V r M f) (gaps n) :=
  fun z hz => (chain_analytic hi hc hv r (scaledTests M f) z hz).const_smul (c := (M:ℂ)^n)

end
end ConformalQFT.Spacetime.Wick
