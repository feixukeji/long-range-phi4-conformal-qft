import ConformalPhi4.Point.Slice

/-! 任意阶、实际临界轨道上的单步积分。标记活动度是环面上的函数，
输出的每个分割分量保持局域性与大场调节子控制。 -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical Point.Labels
set_option maxHeartbeats 2800000
set_option maxRecDepth 5800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a] [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι}
local notation "mxd" => Point.Labels.mixed

def densityMany (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ)
    (n : ℕ) (w : ι → Activities a) (s : Finset ι) (φ : Sm) :=
  mxd (Z (siteWeight a A g m n φ)) (atField (torusK A g m n a) φ)
    (fun i => atField (w i) φ) s

def torusGroup (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ)
    (n : ℕ) (w : ι → Activities (a*P.L)) (s : Finset ι) : Activities a :=
  fun X φ => mxd ((actual a A g m n φ).output (lawAt A a)) (noiseK a A g m n φ)
    (fun i => inNoise (L := P.L) ε φ (w i)) s X

variable {w : ι → Activities (a*P.L)} (ha : 29 ≤ a) (h : A.Critical g m)
  (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)
  (hw : ∀ i ∈ s, Controlled (2*P.κ) (w i))
  (hx : ∀ i ∈ s, ∃ x, At x (w i))

lemma torusGroup_single (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ)
    (n : ℕ) (w : ι → Activities (a*P.L)) (i : ι) :
    torusGroup a A g m n w {i} = torusOne a A g m n 0 (w i) := by
  funext X φ
  rw [torusGroup,mixed_single,torusOne,weighted_zero]
  rfl

lemma torusGroup_at (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) {i : ι} (hi : i ∈ s)
    {x : Site (a*P.L)} (hi' : At x (w i)) :
    At (parent a P.L x) (torusGroup a A g m n w s) := by
  intro X hn
  funext φ
  refine Point.Labels.multi_at _ _ _ _ hi ?_ X hn
  intro Y hY
  funext ζ
  simp [inNoise,hi' Y hY]

include ha h H he hw in
lemma many_input (n : ℕ) :
    ProductInput a A (sourceCost A a 0) (fun φ => corners (noiseK a A g m n φ)
      (fun i => inNoise (L := P.L) ε φ (w i)) s) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [corners,sum_empty,add_zero]
    exact bulk_product ha h n H he _
  | @insert i s hi ih =>
    have hi' := (hw i (mem_insert_self ..)).unweighted (A := A) (a := a)
      (r := sourceCost A a 0) (fun _ => le_add_of_nonneg_right (norm_nonneg _))
    have hh := (ih (fun j hj => hw j (mem_insert_of_mem hj))).add hi'
    simp only [corners,sum_insert hi]
    simp only [corners,Pi.add_def] at hh
    simpa only [add_assoc,add_comm,add_left_comm] using! hh

omit [NeZero a] [NeZero P.L] in
lemma inNoise_at {u : Activities (a*P.L)} {x : Site (a*P.L)}
    (h : At x u) (φ : Sm) : At x (inNoise (L := P.L) ε φ u) := by
  intro X hX
  funext ζ
  simp [inNoise,h X hX]

lemma many_fine (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ)
    (n : ℕ) (w : ι → Activities (a*P.L)) (s : Finset ι) (φ : Sm) :
    shellEval A φ (densityMany (a*P.L) A g m n w s) =
      mxd (Z (actual a A g m n φ).fine) (noiseK a A g m n φ)
        (fun i => inNoise (L := P.L) ε φ (w i)) s := by
  funext ζ
  unfold shellEval densityMany Point.Labels.mixed Point.Labels.coeff
  rw [Finset.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [Pi.smul_apply]
  dsimp only
  rw [Z_eval,fine_eq]
  apply congrArg (fun x : ℂ => ((-1:ℤ)^(s \ t).card) • x)
  unfold blend
  rw [pow_one]
  refine congrArg (Z _) ?_
  funext X
  simp only [corners,atField,noiseK,inNoise,Pi.add_apply,Finset.sum_apply]
  rfl

lemma mark_at_one (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm)
    (w : Activities (a*P.L)) :
    atField (torusOne a A g m n 0 w) φ = (actual a A g m n φ).linear (lawAt A a)
      (noiseK a A g m n φ) (inNoise (L := P.L) ε φ w) := by
  funext X
  rw [atField,torusOne,weighted_zero]; rfl

lemma at_group (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm)
    (w : ι → Activities (a*P.L)) (t : Finset ι) :
    atField (torusGroup a A g m n w t) φ =
      mxd ((actual a A g m n φ).output (lawAt A a)) (noiseK a A g m n φ)
        (fun i => inNoise (L := P.L) ε φ (w i)) t := rfl

include ha h H he hw hx in
theorem densityMany_step (n : ℕ) {φ : Sm} (hp : φ ∈ periodicSet a) :
    Integrable (shellEval A φ (densityMany (a*P.L) A g m n w s)) (lawAt A a) ∧
    integrate P.L (scalingDimension ε) (lawAt A a) (densityMany (a*P.L) A g m n w s) φ =
      vacuum a A g m n *
        (densityMany a A g m (n+1) (fun i => torusOne a A g m n 0 (w i)) s φ +
          ∑ Q ∈ (parts s).erase (singles s),
            densityMany a A g m (n+1) (torusGroup a A g m n w) Q φ) := by
  have h₀ := Point.Labels.step_many (s := s) (actual a A g m n φ)
    (by omega) (by exact_mod_cast P.L1) (lawAt_spec A a) (actual_local n A g m φ)
    (noiseK a A g m n φ) (fun i => inNoise (L := P.L) ε φ (w i))
    (fun i hi => (hx i hi).imp fun _ h => inNoise_at h φ)
    (fun t ht => (many_input ha h H he (s := t) (fun i hi => hw i (ht hi)) n).admissible
      ha h n H (sourceCost_moments A a (j := 0) (located_zero ∅).1) hp)
  rw [many_fine]
  refine ⟨h₀.1,?_⟩
  change (∫ ζ, shellEval A φ (densityMany (a*P.L) A g m n w s) ζ ∂lawAt A a) = _
  rw [many_fine,h₀.2,actual_coarse ha h n hp,output_eval,vacuum_eq]
  simp only [densityMany,mark_at_one,at_group]

end
end ConformalPhi4.Volume
