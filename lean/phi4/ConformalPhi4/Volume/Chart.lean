import ConformalPhi4.Volume.Quotient
import ConformalPhi4.Volume.Tail

/-! Choosing a chart uniformly for all tests with a common support. -/
open MeasureTheory Filter Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS BMS.FluctuationLaw Tiling Classical
local instance (priority := high) chartEq (n : ℕ) : DecidableEq (Site n) :=
  Classical.typeDecidableEq _

variable {a L r : ℕ}

def chart (a r : ℕ) := (box 0 r).image (reduce a)
def unchart (a r : ℕ) := Function.invFunOn (reduce a) (↑(box 0 r) : Set Grid)

lemma box_width (ha : 2*r+2 ≤ a) {x y : Grid} (hx : x ∈ box 0 r) (hy : y ∈ box 0 r)
    (i : Fin 3) : |x i - y i| ≤ (a:ℤ)-2 := by
  have h₁ := abs_le.mp (mem_box.mp hx i)
  have h₂ := abs_le.mp (mem_box.mp hy i)
  rw [Pi.zero_apply] at h₁ h₂
  rw [abs_le]
  omega

lemma unchart_eq (ha : 2*r+2 ≤ a) {x : Grid} (hx : x ∈ box 0 r) :
    unchart a r (reduce a x) = x := by
  have hi : Set.InjOn (reduce a) (↑(box 0 r) : Set Grid) := by
    intro u hu v hv he
    funext i
    exact eq_of_close (a := a) (congrFun he i) ((box_width ha hu hv i).trans_lt (by omega))
  exact hi.leftInvOn_invFunOn hx

theorem chart_lift (ha : 2*r+2 ≤ a) : Lift (chart a r) (unchart a r) := by
  refine lift_of_narrow ?_ ?_
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [unchart_eq ha hy]
  intro x hx y hy i
  obtain ⟨x,hxx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hyy,rfl⟩ := mem_image.mp hy
  rw [unchart_eq ha hxx,unchart_eq ha hyy]
  exact box_width ha hxx hyy i

lemma mem_child_chart [NeZero a] [NeZero L] {X : Finset (Site a)} {x : Site (a*L)} :
    x ∈ children L X ↔ parent a L x ∈ X := by simp [children]

lemma parent_children [NeZero a] [NeZero L] (X : Finset (Site a)) :
    (children L X).image (parent a L) = X := by
  ext i
  constructor
  · intro hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_child_chart.mp hx
  intro hi
  obtain ⟨x,hx⟩ := parent_surjective (a := a) (L := L) i
  exact mem_image.mpr ⟨x,mem_child_chart.mpr (by rwa [hx]),hx⟩

variable {j : E3 → ℝ}

theorem chart_inside (ha : 2*r+2 ≤ a) (hL : 1 ≤ L)
    (hs : ∀ x, j x ≠ 0 → ‖x‖ + 1 ≤ r) :
    Inside j (liftedRegion L (chart a r) (unchart a r)) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hp := zero_lt_one.trans_le hl
  intro x hx
  let y : R3 := (L:ℝ)⁻¹ • DCutoff.euclid x
  have h : nearest y ∈ box 0 r := by
    apply mem_box.mpr
    intro i
    rw [Pi.zero_apply,sub_zero]
    have hi : |y i| ≤ ‖x‖ := by
      change |(L:ℝ)⁻¹ * x i| ≤ ‖x‖
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hl)).trans
        (norm_le_pi_norm x i)
    have hu := abs_le.mp (nearest_bound y i)
    have hv := abs_le.mp hi
    have hw : |(nearest y i : ℝ)| ≤ r := by
      rw [abs_le]; constructor <;> linarith [hs x hx]
    exact_mod_cast hw
  refine ⟨_,mem_image_of_mem (reduce a) h,?_⟩
  rw [unchart_eq ha h]
  intro i
  have he : DCutoff.euclid x i = L * y i := (mul_inv_cancel_left₀ hp.ne' (x i)).symm
  rw [he,← mul_sub,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (nearest_bound y i) hp.le).trans_eq (by ring)

theorem chart_eventually (hL : 1 ≤ L) (M : ℕ) (hj : Ward1.BC j) :
    ∃ r, ∀ᶠ q in atTop, let a := period L M q
      Lift (chart a r) (unchart a r) ∧ Inside j (liftedRegion L (chart a r) (unchart a r)) := by
  obtain ⟨R,hR⟩ := hj.supp
  obtain ⟨r,hr⟩ := exists_nat_gt (R+1)
  refine ⟨r,?_⟩
  filter_upwards [(period_tendsto hL M).eventually (eventually_ge_atTop (2*r+2))] with q ha
  exact ⟨chart_lift ha,chart_inside ha hL (fun x hx => by
    have h : ‖x‖ ≤ R := le_of_not_gt fun h => hx (hR x h)
    linarith)⟩

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ} {D : DCutoff}

/-- No choices of chart or source representatives remain for the depth-one
unit insertion. The bound on the support may be shared by an entire family. -/
theorem chart_ratio [NeZero a] (A : D.Dynamics P ε) (ha : 2*r+2 ≤ a) (ha' : 3 ≤ a)
    {g : ℝ} (hg : 0 < g) {γ : Measure Sm} (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (m : ℝ) (F₀ F₁ : Finset (Site a) → Site a → ℂ)
    (hj : Ward1.BC j) (hs : ∀ x, j x ≠ 0 → ‖x‖ + 1 ≤ r) :
    letI : NeZero P.L := ⟨P.odd.pos.ne'⟩
    let B := children P.L (chart a r)
    let d := scalingDimension ε
    let s := Slice.initial a P.L D d g m 0 F₀ F₁
    let H := s.output γ 0
    let w := fun X => normalized γ j * bareUnit s.fine B X
    let t : ℝ := ↑(a*P.L)
    let b := ∫ x, j x * ∫ y, j y * D.P d (P.L:ℝ)⁻¹ 1 (DCutoff.euclid (x-y))
    let u := fun ζ => (Real.exp (-D.V d g m t ζ) : ℂ)
    Z s.coarse H ≠ 0 ∧
      (∫ ζ, Complex.exp (smearSource j ζ : ℂ) * u ζ ∂γ) / (∫ ζ, u ζ ∂γ) =
        Complex.exp ((b:ℂ)/2) * ∑ X, s.linear γ 0 w X * ratio s.coarse H X := by
  have : NeZero P.L := ⟨P.odd.pos.ne'⟩
  have hB : (children P.L (chart a r)).Nonempty := by
    rw [← image_nonempty (f := parent a P.L),parent_children]
    exact ⟨_,mem_image_of_mem _ (show (0:Grid) ∈ box 0 r from mem_box.mpr fun _ => by simp)⟩
  exact first_ratio A ha' hg law m F₀ F₁ hB hj (f := unchart a r)
    (by rw [parent_children]; exact chart_lift ha)
    (by rw [parent_children]; exact chart_inside ha P.odd.pos hs)

end
end ConformalPhi4.Volume
