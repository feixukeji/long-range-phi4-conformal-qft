import ConformalQFT.MeshSections
import ConformalQFT.MeshShrink

/-! Reblocking the six Taylor coefficients. The mixed term is retained
for each individual cover. Its sum vanishes on the fine block, before
the change of coordinates in the remaining Wick polynomials. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped SchwartzMap Real FourierTransform
open private onsite_shrink from ConformalQFT.MeshShrink
noncomputable section
set_option maxHeartbeats 1500000

abbrev Coefficients := Finset Blk → Fin 6 → ℂ

variable {H L σ : ℕ} {hσ : 2 ≤ σ} {l : Blk}

def extractionValue (H L : ℕ) (d : ℝ) (a : Fin 6 → ℂ) (φ : BMS.Field σ hσ {l}) (z : Site) :=
  let y := (point (H*L) z).ofLp
  extractionPolynomial a ((L:ℝ)^(-d)*blockValue φ y)
    (fun j => (L:ℝ)^(-d-1) * blockPartial φ j y)

def meshExtractR (H L : ℕ) (d : ℝ) (W : Finset Blk) (a : Coefficients)
    (φ : BMS.Field σ hσ {l}) :=
  ∑ X ∈ FSp.clos L W, ∑ x ∈ X.filter (fun x => up (L := L) x = l),
    (∑ z ∈ sites H x.pos, extractionValue H L d (a X) φ z) / (H:ℂ)^3

def rVacuum (L : ℕ) (ct : ℝ) (W : Finset Blk) (l : Blk) (a : Coefficients) :=
  ∑ X ∈ FSp.clos L W, ∑ _x ∈ X.filter (fun x => up (L := L) x = l), wickConstant ct (a X)

def scalePower (L : ℕ) (d : ℝ) (j : ℕ) : ℂ := (↑((L:ℝ)^(3-j*d):ℝ):ℂ)

lemma scale_sq (ho : Odd L) (d c : ℝ) :
    scalePower L d 2 * (↑((L:ℝ)^(-(2*d))*c : ℝ):ℂ) = c * scalePower L d 4 := by
  have hl : (0:ℝ) < L := by exact_mod_cast ho.pos
  unfold scalePower
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← mul_assoc,← Real.rpow_add hl,
    show 3 - (↑(2:ℕ):ℝ) * d + -(2*d) = 3 - (↑(4:ℕ):ℝ) * d by push_cast; ring,mul_comm]

lemma probe_polynomial {a : Coefficients} {x : Blk} {g m : ℂ}
    (hg : ∑ X ∈ sm L x, a X 0 = g) (hm : ∑ X ∈ sm L x, a X 1 = m)
    (hmix : ∀ j : Fin 3, ∑ X ∈ sm L x, a X (j.castAdd 3 + 2) = 0)
    (ct t : ℝ) (v : Fin 3 → ℝ) :
    (∑ X ∈ sm L x, extractionPolynomial (a X) t v) -
      (∑ X ∈ sm L x, wickConstant ct (a X)) =
        onsite g (m+6*(ct:ℂ)*g) ct t := by
  have hz : (∑ X ∈ sm L x, ∑ j : Fin 3, a X (j.castAdd 3 + 2) * (t:ℂ) * (v j:ℂ)) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← Finset.sum_mul,← Finset.sum_mul,hmix j,zero_mul,zero_mul]
  simp only [extractionPolynomial,wickConstant,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,hg,hm,hz,onsite,wick4,wick2]
  push_cast
  ring

lemma kids_sites (ho : Odd L) (hH : Odd H) (hl : l.lev = 1) (f : Site → ℂ) :
    (∑ x ∈ kids L {l}, ∑ z ∈ sites H x.pos, f z) = ∑ z ∈ sites (H*L) l.pos, f z := by
  have hv : ∀ x ∈ kids L {l}, x.lev = 0 := by
    intro x hx
    exact Nat.succ.inj ((congrArg Blk.lev ((Bulk.kids_one ho hl).mp hx)).trans hl)
  rw [← region_sum hH hv,region_kids ho hH (i := 0) (by simpa using hl)]
  simp [region]

theorem extractR_sum (ho : Odd L) (hH : Odd H) (d c : ℝ)
    (hl : l.lev = 1) (φ : BMS.Field σ hσ {l}) (a : Coefficients) (g m : ℂ)
    (hg : ∀ x ∈ kids L {l}, ∑ X ∈ sm L x, a X 0 = g)
    (hm : ∀ x ∈ kids L {l}, ∑ X ∈ sm L x, a X 1 = m)
    (hmix : ∀ x ∈ kids L {l}, ∀ j : Fin 3, ∑ X ∈ sm L x, a X (j.castAdd 3 + 2) = 0) :
    let ct := (L:ℝ)^(-(2*d))*c
    let α₄ := scalePower L d 4 * g
    let α₂ := scalePower L d 2 * m
    (∑ W ∈ sm L l, (meshExtractR H L d W a φ - rVacuum L ct W l a)) =
      meshPotential (H*L) ∅ α₄ (α₂+6*(c:ℂ)*α₄) c φ := by
  intro ct α₄ α₂
  let V (z : Site) := onsite g (m+6*(ct:ℂ)*g) ct
    ((L:ℝ)^(-d)*blockValue φ (point (H*L) z).ofLp)
  have hh : (H:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH.pos.ne'
  have hl' : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
  have hblock (x : Blk) (hx : x ∈ kids L {l}) :
      (∑ X ∈ sm L x, (∑ z ∈ sites H x.pos, extractionValue H L d (a X) φ z) / (H:ℂ)^3) -
        (∑ X ∈ sm L x, wickConstant ct (a X)) = (∑ z ∈ sites H x.pos, V z) / (H:ℂ)^3 := by
    have he (b : ℂ) : b = (∑ _z ∈ sites H x.pos, b) / (H:ℂ)^3 := by
      rw [Finset.sum_const,volume hH,nsmul_eq_mul,Nat.cast_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hh)]
    rw [← Finset.sum_div,Finset.sum_comm,he (∑ X ∈ sm L x, wickConstant ct (a X)),← sub_div,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    exact probe_polynomial (hg x hx) (hm x hx) (hmix x hx) _ _ _
  unfold meshExtractR rVacuum
  rw [Finset.sum_sub_distrib,sum_closed_extraction ho hl,sum_closed_extraction ho hl,
    ← Finset.sum_sub_distrib,Finset.sum_congr rfl hblock,← Finset.sum_div,kids_sites ho hH hl,
    meshPotential_single,Nat.cast_mul,mul_pow (H:ℂ) (L:ℂ),mul_comm ((H:ℂ)^3),← div_div]
  congr 1
  rw [eq_div_iff (pow_ne_zero 3 hl'),mul_comm _ ((L:ℂ)^3),Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold V
  rw [onsite_shrink ho]
  have hm' : scalePower L d 2 * (m + 6*(ct:ℂ)*g) = α₂ + 6*(c:ℂ)*α₄ := by
    unfold α₂ α₄ ct
    linear_combination 6*g * scale_sq ho d c
  simpa only [α₄,scalePower,Nat.cast_ofNat] using congrArg
    (fun b => onsite (scalePower L d 4*g) b c (blockValue φ (point (H*L) z).ofLp)) hm'

def meshVacuum (H L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (gL : ℂ)
    (a : Coefficients) (W : Finset Blk) (l : Blk) :=
  qVacuum (H*L) v gL W l + rVacuum L ((L:ℝ)^(-(2*d))*c) W l a

def meshExtract (H L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (gL : ℂ)
    (a : Coefficients) (W : Finset Blk) (φ : BMS.Field σ hσ {l}) :=
  meshExtractQ (H*L) v gL c W φ + meshExtractR H L d W a φ

def meshCouplings (F : ℝ → ℝ) (s : ℝ) (L k : ℕ) (g m : ℂ) (a : Coefficients) : ℂ × ℂ :=
  let d := (3-2*s)/2
  let c := Shell.covariance F s d L (k+1) 0
  let gL := scalePower L d 4 * g
  let mL := scalePower L d 2 * m
  let α₄ := scalePower L d 4 * ∑ X ∈ sm L FSp.Δ₀, a X 0
  let α₂ := scalePower L d 2 * ∑ X ∈ sm L FSp.Δ₀, a X 1
  (gL - (a₂ F s L k:ℂ)*gL^2 - α₄,
    mL - (a₃ F s L k:ℂ)*gL^2 - α₂ - 6*(c:ℂ)*α₄)

lemma potential_add {X : Finset Blk} (H : ℕ) (Y : Finset Site)
    (g m g' m' : ℂ) (c : ℝ) (φ : BMS.Field σ hσ X) :
    meshPotential H Y g m c φ + meshPotential H Y g' m' c φ =
      meshPotential H Y (g+g') (m+m') c φ := by
  simp only [meshPotential,← Finset.sum_add_distrib,← add_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold onsite
  ring

theorem potential_update_of_sums {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {s : ℝ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (he : s ∈ Ioc (3/4:ℝ) (4/5))
    (ho : Odd L) (k : ℕ) (hl : l.lev = 1) (φ : BMS.Field σ hσ {l}) (g m : ℂ)
    (a : Coefficients)
    (hs : ∀ x ∈ kids L {l}, (∀ j : Fin 6, ∑ X ∈ sm L x, a X j = ∑ X ∈ sm L FSp.Δ₀, a X j) ∧
      ∀ i : Fin 3, ∑ X ∈ sm L x, a X (i.castAdd 3 + 2) = 0) :
    let H := L^k
    let d := (3-2*s)/2
    let v := added F s L k
    let c := Shell.covariance F s d L (k+1) 0
    let gL := scalePower L d 4 * g
    let mL := scalePower L d 2 * m
    let gm := meshCouplings F s L k g m a
    meshPotential (H*L) ∅ gm.1 gm.2 c φ = meshPotential (H*L) ∅ gL mL c φ -
      ∑ W ∈ sm L l, (meshExtract H L d c v gL a W φ - meshVacuum H L d c v gL a W l) := by
  intro H d v c gL mL gm
  have hq := extractQ_sum hB hF hn he ho k gL c φ
  rw [pow_succ] at hq
  have hr := extractR_sum ho (show Odd H from ho.pow) d c hl φ a _ _
    (fun x hx => (hs x hx).1 0) (fun x hx => (hs x hx).1 1) (fun x hx => (hs x hx).2)
  apply eq_sub_iff_add_eq.mpr
  simp only [meshExtract,meshVacuum,add_sub_add_comm,Finset.sum_add_distrib]
  rw [hq,hr,← add_assoc,potential_add,potential_add]
  dsimp only [gm,meshCouplings,gL,mL,c,d]
  congr 1 <;> ring

end
end ConformalQFT.Lattice.Mesh
