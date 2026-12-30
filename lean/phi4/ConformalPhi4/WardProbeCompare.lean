import ConformalPhi4.WardProbeReduction

/-! A fixed-region comparison for an approximate pure insertion. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)
variable {u v z : Data A} (hX : IsPoly P.L 0 X)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
open Joint

include G hw hp ht ha in
lemma Context.shell_cost (n : ℕ) (hb : U.charge A w ≤ ENNReal.ofReal a) :
    let t := shellImage A g m n j (values w)
    Summable (fun Y => t Y 0 * hole A g m (n+1) Y) ∧
      ‖terminal A g m (n+1) t‖ ≤ stepPrice U T * a := by
  obtain ⟨y,hy⟩ := hw.1.1.1
  have h := relabel_support (weighted_step F.critical G.ready hp ht n hw).1
  have h₁ := (G.star_step hw hp ht n).trans (mul_le_mul_of_nonneg_left hb zero_le)
  rw [← ENNReal.ofReal_mul (step_pos U T).le] at h₁
  exact terminal_error (G.links.input.bound (n+1)) (y := parentMark P.L y) rfl h.1
    (fun Y hn => h.2.1 Y (fun e => hn (e (next_mem _ hy)))) (mul_nonneg (step_pos U T).le ha) h₁

def comparePrice (D : DCutoff) (U : PairPlan P) (T M : ℝ) (r : ℕ) (a d : ℝ) :=
  stepPrice U T * (translatedPrice D U M r * d) +
    U.src.clean T * (translatedPrice D U M r * (a+d))

include G hp ht hf hr hS in
theorem Context.compare_region (n : ℕ)
    (hu : Budget A X u a) (hd : 0 ≤ d)
    (he : Budget A X (u-v) (d*ε^(1/2:ℝ)))
    (hoff : ∀ Y, Y ≠ X → v Y = fun _ => 0) :
    let z := translate A (offset A n f) v
    |finalValue A g m n 1 j (translate A (offset A n f) u) -
      (tiltedIntegral A j X z * uncoveredRatio A g m n X).re| ≤
      comparePrice D U T M r a d * ε^(1/2:ℝ) := by
  intro z
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hm : ε ≤ ε^(1/2:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num : (1/2:ℝ) ≤ 1)
  have hq : ε^(1/2:ℝ) ≤ 1 := Real.rpow_le_one hε.le hε' (by norm_num)
  have hv := hu.sub (he.mono (mul_le_of_le_one_right hd hq))
  rw [sub_sub_cancel] at hv
  obtain ⟨w,ew,hw,_⟩ := Budget.translated G hf hr hu n
  obtain ⟨p,ep,hp',bp⟩ := Budget.translated G hf hr hv n
  obtain ⟨q,eq,hq',bq⟩ := Budget.translated G hf hr he n
  have hw' : values q = values w - values p := by rw [eq,ew,ep]; rfl
  have hf' : ∀ Y, Y ≠ X → (p Y).toFun = fun _ => 0 := by
    intro Y hY
    change values p Y = _
    rw [ep]
    funext φ
    simp only [translate,hoff Y hY]
  have hp₀ := translated_pos U D hf.2.1 r
  have hc := U.src.clean_pos T
  have ha := hu.nn
  have h₁ := G.one_region hp' hp ht (mul_nonneg hp₀.le hv.nn) hS hf' n bp
  obtain ⟨hq₁,h₂⟩ := G.shell_cost hq' hp ht (mul_nonneg hp₀.le he.nn) n bq
  have hp₁ := (G.shell_cost hp' hp ht (mul_nonneg hp₀.le hv.nn) n bp).1
  let W := fun t => shellImage A g m n j t
  let R := fun t => terminal A g m (n+1) (W (values t))
  have hR : R w = R q + R p := by
    unfold R terminal terminalSum
    rw [← hq₁.tsum_add hp₁]
    refine tsum_congr fun Y => ?_
    have e : W (values q) = W (values w) - W (values p) := by
      rw [show W (values q) = toFineLayer P.L (oneMark A g m n j (values q)) from rfl,
        G.ready.source.subtract F.critical hq' hp.1 ht hw hp' hw' n,map_sub]
      rfl
    change W (values w) Y 0 * _ = W (values q) Y 0 * _ + W (values p) Y 0 * _
    rw [e,Pi.sub_apply,Pi.sub_apply,sub_mul,sub_add_cancel]
  rw [← ew,show z = values p from ep.symm]
  change |(R w).re - _| ≤ _
  rw [← Complex.sub_re,hR,add_sub_assoc]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    ((add_le_add h₂ h₁).trans ?_))
  unfold comparePrice
  rw [add_mul,mul_assoc (stepPrice U T),mul_assoc (translatedPrice D U M r),
    mul_right_comm (U.src.clean T)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
