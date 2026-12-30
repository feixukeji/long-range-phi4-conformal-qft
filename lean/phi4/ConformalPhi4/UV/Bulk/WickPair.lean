import ConformalPhi4.UV.Bulk.Kernel

/-! 双点 Wick 多项式。把两次距离幂从二次和四次差中提出。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

namespace Bilocal

variable {X : Finset Blk} {h b d c c' r r' : ℝ} {φ : Space X}
    {u v : Space X → ℝ}
local notation "V" => Space X

def p₃ (h b : ℝ) :=
  2*((2*h)^3*(2*h)^3) +
  2*(2*(‖(3:ℂ)‖*b)*(2*(h*(2*h)^3) + 2*((2*h)^3*h))) +
  2*(2*(2*(‖(9:ℂ)‖*(2*b)^2)*h)*h) +
  2*(2*(2*(‖(9:ℂ)‖*b)*(2*h)^2)*(2*h)^2) +
  2*(2*(2*(‖(9:ℂ)‖*b)*b)*((2*h)^2+(2*h)^2)) +
  2*(2*(‖(9:ℂ)‖*(2*b)^2)*b) +
  2*(2*(2*(‖(18:ℂ)‖*(2*b)^2)*h)*h) +
  2*(‖(6:ℂ)‖*(2*b)^3)

def p₂ (h b : ℝ) :=
  2*((2*(6*h))^2*(2*(h+h))^2) +
  2*(2*(‖(4:ℂ)‖*b)*(2*(6*h))^2) +
  2*(2*(2*(‖(8:ℂ)‖*b)*h)*h) +
  2*(2*(‖(4:ℂ)‖*b)*(b+b))

def p₁ (h b : ℝ) := (2*(6*h))^2 + 2*(‖(2:ℂ)‖*b)

lemma third (hc : Near b d c c') (hr : Near b d r r')
    (U : Deg h d φ 1 h (fun x => (u x:ℂ)) (fun x => (u x:ℂ)))
    (V' : Deg h d φ 1 h (fun x => (v x:ℂ)) (fun x => (v x:ℂ))) :
    Deg h d φ 6 (p₃ h b) (fun x => (W33 (u x) (v x) c r:ℂ))
      (fun x => (W33 (u x) (v x) c' r':ℂ)) := by
  have C := hc.deg U.hh U.hd φ
  have R := hr.deg U.hh U.hd φ
  have k (z : ℂ) := Deg.scalar U.hh U.hd φ z
  have a := (U.pow 3).mul (V'.pow 3)
  have a₁ := ((k 3).mul C).mul ((U.mul (V'.pow 3)).add ((U.pow 3).mul V'))
  have a₂ := (((k 9).mul (C.pow 2)).mul U).mul V'
  have a₃ := (((k 9).mul R).mul (U.pow 2)).mul (V'.pow 2)
  have a₄ := (((k 9).mul C).mul R).mul ((U.pow 2).add (V'.pow 2))
  have a₅ := ((k 9).mul (C.pow 2)).mul R
  have a₆ := (((k 18).mul (R.pow 2)).mul U).mul V'
  have a₇ := (k 6).mul (R.pow 3)
  unfold W33; push_cast
  exact (((((((a.sub a₁).add a₂).sub a₃).add a₄).sub a₅).add a₆).sub a₇)

def diff₂ (u v c r t : ℝ) :=
  ((u-v)/t)^2 * (u+v)^2 - 4*c*((u-v)/t)^2 - 8*((c-r)/t^2)*u*v + 4*((c-r)/t^2)*(c+r)

def diff₁ (u v c r t : ℝ) := ((u-v)/t)^2 - 2*((c-r)/t^2)

lemma cancel (u v c r : ℝ) {t : ℝ} (ht : 0 < t) :
    W22 u v c r = t^2 * diff₂ u v c r t ∧ W11 u v c r = t^2 * diff₁ u v c r t := by
  unfold W22 W11 diff₂ diff₁
  constructor <;> field_simp <;> ring

lemma lower {t : ℝ} (hc : Near b d c c') (hr : Near b d r r')
    (hs : Near b d (((c-r)/t^2:ℝ):ℂ) (((c'-r')/t^2:ℝ):ℂ))
    (U : Deg h d φ 1 h (fun x => (u x:ℂ)) (fun x => (u x:ℂ)))
    (V' : Deg h d φ 1 h (fun x => (v x:ℂ)) (fun x => (v x:ℂ)))
    (D : Deg h d φ 1 (6*h) (fun x => (((u x-v x)/t:ℝ):ℂ)) (fun x => (((u x-v x)/t:ℝ):ℂ))) :
    Deg h d φ 4 (p₂ h b) (fun x => (diff₂ (u x) (v x) c r t:ℂ))
      (fun x => (diff₂ (u x) (v x) c' r' t:ℂ)) ∧
    Deg h d φ 2 (p₁ h b) (fun x => (diff₁ (u x) (v x) c r t:ℂ))
      (fun x => (diff₁ (u x) (v x) c' r' t:ℂ)) := by
  have C := hc.deg U.hh U.hd φ
  have R := hr.deg U.hh U.hd φ
  have S := hs.deg U.hh U.hd φ
  have k (z : ℂ) := Deg.scalar U.hh U.hd φ z
  have a := (D.pow 2).mul ((U.add V').pow 2)
  have a₁ := ((k 4).mul C).mul (D.pow 2)
  have a₂ := (((k 8).mul S).mul U).mul V'
  have a₃ := ((k 4).mul S).mul (C.add R)
  simp only [diff₂,diff₁,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  exact ⟨((a.sub a₁).sub a₂).add a₃,(D.pow 2).sub ((k 2).mul S)⟩

def raw (g : ℂ) (C : E3 → ℝ) (w : WeightedKernels) (z : E3 × E3) (φ : V) :=
  let u := fieldValue φ z.1
  let v := fieldValue φ z.2
  let y := z.1 - z.2
  let r : R3 := WithLp.toLp 2 y
  g ^ 2 * (8 * w.rep 0 r * (W33 u v (C 0) (C y) : ℂ) -
    18 * w.rep 1 r * (W22 u v (C 0) (C y) : ℂ) -
    24 * w.rep 2 r * (W11 u v (C 0) (C y) : ℂ))

def normalized (g : ℂ) (C : E3 → ℝ) (w : WeightedKernels) (z : E3 × E3) (φ : V) :=
  let u := fieldValue φ z.1
  let v := fieldValue φ z.2
  let y := z.1 - z.2
  g ^ 2 * (8 * rep w 0 y * (W33 u v (C 0) (C y) : ℂ) -
    18 * rep w 1 y * (diff₂ u v (C 0) (C y) ‖y‖ : ℂ) -
    24 * rep w 2 y * (diff₁ u v (C 0) (C y) ‖y‖ : ℂ))

lemma raw_eq (g : ℂ) (C : E3 → ℝ) (w : WeightedKernels) {z : E3 × E3} (hz : 0 < ‖z.1-z.2‖) :
    raw (X := X) g C w z = normalized g C w z := by
  funext φ
  obtain ⟨ha,hb⟩ := cancel (fieldValue φ z.1) (fieldValue φ z.2) (C 0) (C (z.1-z.2)) hz
  simp only [raw,normalized,ha,hb,Complex.ofReal_mul,Complex.ofReal_pow,rep,
    show orderK 0 = 0 from rfl,show orderK 1 = 2 from rfl,show orderK 2 = 2 from rfl]
  ring

def rawCost (h b : ℝ) :=
  2*((2*b)^2 * (2*(2*(‖(8:ℂ)‖*b)*p₃ h b) +
    2*(2*(‖(18:ℂ)‖*b)*p₂ h b) + 2*(2*(‖(24:ℂ)‖*b)*p₁ h b)))

lemma rawCost_nn (hh : 0 ≤ h) (hb : 0 ≤ b) : 0 ≤ rawCost h b := by
  unfold rawCost p₁ p₂ p₃
  positivity

theorem raw_point {g g' : ℂ} {C D : E3 → ℝ} {w w' : WeightedKernels}
    {L i : ℕ} (hL : 0 < L) (hx : IsPoly L i X) (B : TraceBound 6 (by decide) X)
    (hh : 1 ≤ h) (hd : 0 ≤ d) (hg : Near b d g g') (hc : CovPair b d C D)
    {z : E3 × E3} (hz : z ∈ tX X) (hr : 0 < ‖z.1-z.2‖)
    (hw : ∀ p, Near (b*nk (z.1-z.2)) d (rep w p (z.1-z.2)) (rep w' p (z.1-z.2))) (φ : V) :
    Deg h d φ 6 (rawCost h b * nk (z.1-z.2)) (raw g C w z) (raw g' D w' z) := by
  obtain ⟨U,V',T⟩ := inputs B hL hx hz hr hh hd φ
  let u := fun ψ : V => fieldValue ψ z.1
  let v := fun ψ : V => fieldValue ψ z.2
  have a := third (u := u) (v := v) (hc 0).1 (hc (z.1-z.2)).1 U V'
  obtain ⟨a₂,a₁⟩ := lower (u := u) (v := v) (hc 0).1 (hc (z.1-z.2)).1 (hc.ratio hr) U V' T
  have ha (p : Fin 3) (n : ℂ) := (Deg.scalar U.hh hd φ n).mul ((hw p).deg U.hh hd φ)
  have ht := ((hg.deg U.hh hd φ).pow 2).mul ((((ha 0 8).mul a).sub ((ha 1 18).mul a₂)).sub
    ((ha 2 24).mul a₁))
  rw [raw_eq _ _ _ hr,raw_eq _ _ _ hr]
  refine ht.mono ?_
  unfold rawCost
  exact le_of_eq (by ring)


end Bilocal

end
end ConformalPhi4.Flow.FC.UV.Bulk
