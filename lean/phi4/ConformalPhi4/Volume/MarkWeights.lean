import ConformalPhi4.Volume.AnchorCost
import ConformalPhi4.Volume.SourceCube

/-! Charging both marked inputs to positive small numerical activities.
Only the factors meeting the designated anchors incur the large multipliers. -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS JetN Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε t : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {x y : Site (a*P.L)} {r : Sm → ℝ} {k l : Pol (a*P.L) ℝ}
  {K H : Sm → Activities (a*P.L)} {w : Activities (a*P.L)} {j : E3 → ℝ}

def Charge (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (x y : Site (a*P.L))
    (t : ℝ) (r : Sm → ℝ) (K : Sm → Activities (a*P.L)) (k : Pol (a*P.L) ℝ) : Prop :=
  (∀ Y, 0 ≤ k Y) ∧ (∀ φ Y, Measurable (K φ Y)) ∧
  ∀ (X : Finset (Site a)) (Y), Y ⊆ children P.L X →
    ∀ φ ∈ periodicSet a, ∀ f, Direction A.S.rg.h X f → ∀ ζ ∈ periodicSet (↑(a*P.L):ℝ),
      let g := fun s : ℝ => K (φ+s • f) Y ζ
      ContDiff ℝ 9 g ∧ Jn 9 g 0 ≤
        k Y * twoCost x y t Y * atCost x (r ζ) Y * jr A Y (down P.L ε φ) ζ ^ 2

lemma Charge.add (h : Charge a A x y t r K k) (h' : Charge a A x y t r H l) :
    Charge a A x y t r (K+H) (k+l) := by
  refine ⟨fun Y => add_nonneg (h.1 Y) (h'.1 Y),
    fun φ Y => (h.2.1 φ Y).add (h'.2.1 φ Y),?_⟩
  intro X Y hy φ hp f hf ζ hz g
  obtain ⟨hd,hb⟩ := h.2.2 X Y hy φ hp f hf ζ hz
  obtain ⟨hd',hb'⟩ := h'.2.2 X Y hy φ hp f hf ζ hz
  refine ⟨hd.add hd',(Jn_add_le hd hd' 0).trans ?_⟩
  rw [Pi.add_apply,add_mul,add_mul,add_mul]
  exact add_le_add hb hb'

lemma Charge.weaken (h : Charge a A x y t r K k)
    (ht : 1 ≤ t) (hr : ∀ ζ, 1 ≤ r ζ) (hl : ∀ Y, k Y ≤ l Y) :
    Charge a A x y t r K l := by
  refine ⟨fun Y => (h.1 _).trans (hl Y),h.2.1,?_⟩
  intro X Y hy φ hp f hf ζ hz
  obtain ⟨hd,hb⟩ := h.2.2 X Y hy φ hp f hf ζ hz
  exact ⟨hd,hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hl Y) (zero_le_one.trans (twoCost_one ht _ _ _)))
    (zero_le_one.trans (atCost_one (hr _) _ _))) (sq_nonneg _))⟩

lemma JetBd.enlarge {b κ τ h : ℝ} {a : ℕ} {Y : Finset (Site a)} {u : Sm → ℂ}
    (hu : JetBd h κ Y u b) (hb : 0 ≤ b) (ht : κ ≤ τ) : JetBd h τ Y u b := by
  intro φ hp f hf
  obtain ⟨hd,hj⟩ := hu φ hp f hf
  exact ⟨hd,hj.trans (mul_le_mul_of_nonneg_left (prod_le_prod
    (fun _ _ => (Real.exp_pos _).le) (fun _ _ => G_le ht _ _)) hb)⟩

theorem charge_of_jet (ht : 1 ≤ t) (hr : ∀ ζ, 1 ≤ r ζ)
    (hw : Local w) (hk : ∀ Y, 0 ≤ k Y)
    (hb : ∀ Y, JetBd A.S.rg.h (2*P.κ) Y (w Y) (k Y))
    (q : Sm → ℂ) (hm : Measurable q) {l : Pol (a*P.L) ℝ} (hl : ∀ Y, 0 ≤ l Y)
    (hc : ∀ Y, w Y ≠ 0 → ∀ ζ, ‖q ζ‖ * k Y ≤ l Y * twoCost x y t Y * atCost x (r ζ) Y) :
    Charge a A x y t r (fun φ Y => q * inNoise (L := P.L) ε φ w Y) l := by
  refine ⟨hl,fun φ Y => hm.mul (local_meas (hw.noise P.odd ε φ Y)),?_⟩
  intro X Y hy φ hp f hf ζ hz g
  by_cases hn : w Y = 0
  · have he : g = fun _ => 0 := by funext s; simp [g,inNoise,hn]
    rw [he,Jn_const,norm_zero]
    exact ⟨contDiff_const,mul_nonneg (mul_nonneg (mul_nonneg (hl Y)
      (zero_le_one.trans (twoCost_one ht _ _ _))) (zero_le_one.trans (atCost_one (hr _) _ _)))
      (sq_nonneg _)⟩
  have hp' := down_add_periodic hp hz ε
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  obtain ⟨h₁,h₂⟩ := hb Y _ hp' _ ((hf.down P.odd hd).subset hy)
  have he : g = fun s => q ζ * along (w Y) (down P.L ε φ+ζ) (down P.L ε f) s := by
    funext s
    simp only [g,Pi.mul_apply,inNoise,down_line,along,add_right_comm _ ζ]
  rw [he,Jn_smul]
  refine ⟨contDiff_const.mul h₁,(mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans ?_⟩
  rw [← mul_assoc,show reg (2*P.κ) Y (down P.L ε φ + ζ) =
    reg P.κ Y (down P.L ε φ + ζ)^2 by rw [reg_pow]; norm_num]
  exact mul_le_mul (hc Y hn ζ) (pow_le_pow_left₀ (reg_pos ..).le (jr_large A Y hp') _)
    (sq_nonneg _) ((mul_nonneg (norm_nonneg _) (hk _)).trans (hc Y hn ζ))

def discount {a : ℕ} (t : ℝ) (k : Pol a ℝ) : Pol a ℝ := fun Y => k Y / t

theorem charge_mark (ht : 1 ≤ t) (hw : Local w) (hk : ∀ Y, 0 ≤ k Y)
    (hb : ∀ Y, JetBd A.S.rg.h (2*P.κ) Y (w Y) (k Y)) (hx : At x w)
    (hj : Ward1.BC j) (y : Site (a*P.L)) :
    Charge a A x y t (sourceEnvelope A j (lawAt A a)) (fun φ => weighted A a j φ w)
      (discount t (fun Y => markScale A j * k Y)) := by
  have ht' := zero_lt_one.trans_le ht
  refine charge_of_jet ht (fun _ => le_max_left _ _) hw hk hb _
    (((FluctuationLaw.smearSource_measurable hj).complex_ofReal.sub_const _).cexp)
    (fun Y => div_nonneg (mul_nonneg (markScale_pos _ _).le (hk Y)) ht'.le) ?_
  intro Y hy ζ
  have hi : x ∈ Y := by_contra fun h => hy (hx Y h)
  have hi' (s : ℝ) : atCost x s Y = s := if_pos hi
  rw [discount,twoCost,hi',hi',← mul_assoc,div_mul_cancel₀ _ ht'.ne']
  refine (mul_le_mul_of_nonneg_right (normalized_le A j _ ζ) (hk Y)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (mul_nonneg (markScale_pos _ _).le (hk Y)) (atCost_one ht _ _))
    (zero_le_one.trans (le_max_left _ _))

theorem charge_second (ht : 1 ≤ t) (hr : ∀ ζ, 1 ≤ r ζ) (hw : Local w) (hk : ∀ Y, 0 ≤ k Y)
    (hb : ∀ Y, JetBd A.S.rg.h (2*P.κ) Y (w Y) (k Y)) (hy : At y w)
    (x : Site (a*P.L)) :
    Charge a A x y t r (fun φ => inNoise (L := P.L) ε φ w) (discount t k) := by
  have ht' := zero_lt_one.trans_le ht
  have hh : (fun φ Y => (1:Sm → ℂ) * inNoise (L := P.L) ε φ w Y) =
      (fun φ => inNoise (L := P.L) ε φ w) := by simp
  rw [← hh]
  refine charge_of_jet ht hr hw hk hb _ measurable_const (fun Y => div_nonneg (hk Y) ht'.le) ?_
  intro Y hn ζ
  have hi : y ∈ Y := by_contra fun h => hn (hy Y h)
  change ‖(1:ℂ)‖ * k Y ≤ _
  rw [norm_one,one_mul,discount,twoCost,show atCost y t Y = t from if_pos hi,
    mul_comm (atCost x t Y),← mul_assoc,div_mul_cancel₀ _ ht'.ne']
  exact (le_mul_of_one_le_right (hk _) (atCost_one ht _ _)).trans
    (le_mul_of_one_le_right (mul_nonneg (hk _) (zero_le_one.trans (atCost_one ht _ _)))
      (atCost_one (hr _) _ _))

end
end ConformalPhi4.Volume
