import ConformalPhi4.WardWickAtom

/-! A one-block input has just one nonzero principal summand. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}
variable {y : Blk} {z : E3} {j : Power} {M : FluctuationLaw D}
  {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X} {ho : Odd L}
  (T : StepLine M ho u K w y) (hy : y.lev = 0) (hz : z ∈ cube y.pos)
  (hw : (fun X => (w X).toFun) = atom y z j u.g u.m ((D.C : E3 → ℝ) 0))
local notation "p" => up (L := L) y

lemma up_single (L : ℕ) (y : Blk) : ∀ x ∈ ({y} : Finset Blk),
    up (L := L) x ∈ ({up (L := L) y} : Finset Blk) := by simp

include hw in
lemma w_at : (w {y}).toFun = mark (anchor y) z j u.g u.m ((D.C : E3 → ℝ) 0) :=
  (congrFun hw _).trans at_anchor

include hw in
lemma w_off (hn : X ≠ {y}) : (w X).toFun = fun _ => 0 :=
  (congrFun hw X).trans (off hn)

include T hw hy in
lemma principal (hx : IsPoly L 1 X) :
    T.bare X = principalMap ho e D.cov M.P u.g u.m y w X := by
  refine T.bare_eq_principal ?_ ?_ hx
  · intro Z hZ φ
    exact congrFun (w_off (X := Z) hw (fun he => hZ (he.symm ▸ single_poly L hy))) φ
  · intro Z hZ φ
    exact congrFun (w_off (X := Z) hw (fun he => hZ (he.symm ▸ mem_singleton_self _))) φ

include hw in
lemma zero_term (hn : X ≠ {y}) (Z : Finset Blk) (φ : Field σ hσ Z) :
    principalTerm ho e D.cov M.P u.g u.m w Z X φ = 0 := by
  unfold principalTerm
  split_ifs
  · simp [meanMark,w_off hw hn]
  · rfl

include T hw hy in
theorem bare_off (hx : IsPoly L 1 X) (hn : X ≠ {p}) :
    T.bare X = fun _ => 0 := by
  rw [principal T hy hw hx]
  funext φ
  refine sum_eq_zero fun Z hZ => zero_term hw ?_ _ _
  intro he
  subst Z
  have he' := (mem_filter.mp (mem_filter.mp hZ).1).2.2
  rw [image_singleton] at he'
  exact hn he'.symm

include T hw hy in
theorem bare_at :
    T.bare {p} = term ho (up_single L y) M (w {y}) u.g u.m := by
  have hi : (p).lev = 1 := by simp [up,hy]
  have hx := single_poly L hi
  have hm : ({y} : Finset Blk) ∈ legalFibre L y {p} := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,mem_singleton_self _,image_singleton _ _⟩,
      single_poly L hy⟩
    exact singleton_subset_iff.mpr ((mem_kids ho (i := 0) hx.2).mpr (mem_singleton_self _))
  rw [principal T hy hw hx]
  funext φ
  rw [principalMap,sum_eq_single_of_mem _ hm (fun X _ hn => zero_term hw hn _ _),
    principalTerm,dif_pos (up_single L y)]
  rfl

def lead (M : FluctuationLaw D) (u : StepInput σ hσ) (y : Blk) (z : E3) (j : Power) :
    RemainderData σ hσ :=
  rate L e j • atom (up (L := L) y) ((L:ℝ)⁻¹ • z) j (Weights.next M u).1 (Weights.next M u).2
    ((D.Cp : E3 → ℝ) 0)

lemma lead_at :
    lead M u y z j {p} = predicted M u (anchor p) ((L:ℝ)⁻¹ • z) j := by
  funext φ; rw [lead,Pi.smul_apply,at_anchor,Pi.smul_apply,Complex.real_smul]; rfl

include T hw hy in
theorem single_diff (hx : IsPoly L 1 X) (hn : X ≠ {p}) :
    (T.bare - lead M u y z j) X = fun _ => 0 := by
  rw [Pi.sub_apply,bare_off T hy hw hx hn,lead,Pi.smul_apply,off hn]
  funext φ
  simp

end
end ConformalPhi4.BMS.Wick
