import ConformalQFT.MeshFresh
import ConformalQFT.MeshRich
import ConformalQFT.MeshRight
import ConformalQFT.MeshWeights
import ConformalQFT.MeshLead

/-! The complete second coefficient of the mesh transformation. The
local terms from two quartic vertices cancel the quadratic extraction
on the same coarse cover. -/
namespace ConformalQFT.Lattice.Mesh.Step
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Polymer Extraction
open BMS.Order.Interpolation
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option Elab.async false

variable {L H σ : ℕ} {hσ : 2 ≤ σ} {Z X : Finset Blk}

lemma second_sum (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (hH : Odd H) (k : ℕ)
    (hz : IsPoly L 1 Z) (g : ℂ) {w : Kernels} {A : ℝ} (hw : KernelBound H A w)
    (φ : BMS.Field σ hσ Z) :
    let d := (3-2*s)/2
    let C := Shell.covariance F s d L k
    let D := Shell.covariance F s d L (k+1)
    let ct := fun z => (L:ℝ)^(-(2*d))*D z
    let v := added F s L k
    let b := scalePower L d 4*g
    (∑ X ∈ Quad.index L Z, previous H ho d g D w φ X) +
      (∑ X ∈ Quad.index L Z, fresh H L d g C ct φ X) =
      meshQ (H*L) L 1 b D (nextKernel F s L k + transferKernel L d w) φ +
        (if Z ∈ SmA L (nb Z) then ∑ l ∈ Z, subtraction (H*L) v b (D 0) φ Z l else 0) := by
  intro d C D ct v b
  have h : (∑ X ∈ Quad.index L Z, previous H ho d g D w φ X) =
      meshQ (H*L) L 1 b D (transferKernel L d w) φ := by
    simpa only [previous,b,scalePower,Nat.cast_ofNat] using meshQ_transfer ho hH hz d g D hw φ
  have h' : (∑ X ∈ Quad.index L Z, fresh H L d g C ct φ X) =
      meshQ (H*L) L 1 b D (nextKernel F s L k) φ +
        (if Z ∈ SmA L (nb Z) then ∑ l ∈ Z, subtraction (H*L) v b (D 0) φ Z l else 0) :=
    fresh_sum F s ho hH k hz g φ
  rw [h,h',meshQ_add]
  abel

lemma counter_lead (H L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (g : ℂ) (a : Coefficients)
    (φ : BMS.Field σ hσ Z) (W : Finset Blk) (l : Blk) :
    Lead (fun z => counter H L d c v g a φ z W l) (subtraction (H*L) v g c φ W l) := by
  by_cases h : l ∈ Z
  · simp only [counter,subtraction,dif_pos h]
    exact Lead.cubic ..
  · simp only [counter,subtraction,dif_neg h]
    exact Lead.zero

lemma vacuum_data (H L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (g : ℂ) (a : Coefficients) (l : Blk) :
    DifferentiableAt ℂ (fun z => vacuum H L d c v g a z l) 0 ∧ vacuum H L d c v g a 0 l = 0 := by
  unfold vacuum
  exact ⟨by fun_prop,by simp⟩

variable {K F : 𝓢(ℝ,ℝ)} {s : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5))

lemma left_expansion (ho : Odd L) (k : ℕ) (d : ℝ) (C : Site → ℝ) (ct : ℝ)
    (u : Input σ hσ) (hg : 0 < u.g.re) (φ : BMS.Field σ hσ Z) (X : Finset Blk) :
    let P := noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    Expansion P (fun z ζ => factorK (L^k) ho d C ct u.withoutR φ z X ζ)
      0 (secondK (L^k) ho d C ct u φ X) := by
  intro P
  by_cases hu : ∀ x ∈ X, up (L := L) x ∈ Z
  swap
  · unfold secondK
    simp only [factorK,dif_neg hu]
    exact Expansion.zero
  let ψ := shrinkField ho d hu φ
  have hq := rich_meshQ hs hn he ho k u.g C u.w ψ
  have ht : Rich P (secondK (L^k) ho d C ct u φ X) := by
    unfold secondK
    simp only [dif_pos hu]
    exact hq.mul (Rich.const _)
  have hu' := (hq.mul (rich_exp hs hn he ho k u.g u.m hg (C 0) ψ)).sub ht
  have hex := Expansion.cubic (a := 0) (Rich.const _) ht hu' (by simp)
  unfold secondK at hex ⊢
  simp only [factorK,dif_pos hu,Input.withoutR,doubleActivity,Input.activity,Q.weighted,
    add_zero,Pi.zero_apply,mul_zero,zero_add,ψ] at hex ⊢
  exact hex

lemma left_lead (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) (ho : Odd L)
    (k : ℕ) (u : Input σ hσ) (hg : 0 < u.g.re) (φ : BMS.Field σ hσ Z)
    (hx : X.image (up (L := L)) = Z) :
    let d := (3-2*s)/2
    let C := Shell.covariance F s d L k
    let D := Shell.covariance F s d L (k+1)
    let ct := (L:ℝ)^(-(2*d))*D 0
    let P := noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    Lead (fun z => ∫ ζ, factorK (L^k) ho d C ct u.withoutR φ z X ζ ∂P)
      (Extraction.wt (omitted (L^k) ho d u.g u.m ct φ) X * previous (L^k) ho d u.g D u.w φ X) := by
  intro d C D ct P
  have hu : ∀ x ∈ X, up (L := L) x ∈ Z := fun x h => hx ▸ Finset.mem_image_of_mem _ h
  have hv := (left_expansion hs hn he ho k d C ct u hg φ X).average
  have eq : (∫ ζ, secondK (L^k) ho d C ct u φ X ζ ∂P) =
      Extraction.wt (omitted (L^k) ho d u.g u.m ct φ) X * previous (L^k) ho d u.g D u.w φ X := by
    simp only [secondK,dif_pos hu,integral_mul_const,previous,weight_subset ho ho.pow d u.g u.m ct φ hu]
    rw [mul_comm]
    exact congrArg (_ * ·) (meshQ_average hs hn he hc ho k 0 u.g u.w (shrinkField ho d hu φ)).2
  rw [← eq]
  exact hv

theorem quadratic_lead (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (ho : Odd L) (k : ℕ) (u : Input σ hσ) (hg : 0 < u.g.re)
    {A : ℝ} (hw : KernelBound (L^k) A u.w) (hz : IsPoly L 1 Z) (φ : BMS.Field σ hσ Z) :
    let P := noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    Lead (fun z => path F s ho k P u.withoutR z Z φ) (second F s L k u Z φ) := by
  intro P
  let H := L^k
  have hH : Odd H := ho.pow
  let d := (3-2*s)/2
  let C := Shell.covariance F s d L k
  let D := Shell.covariance F s d L (k+1)
  let T := fun z => (L:ℝ)^(-(2*d))*D z
  let v := added F s L k
  let b := scalePower L d 4 * u.g
  let a := probes u.withoutR P (T 0)
  let w := omitted H ho d u.g u.m (T 0) φ
  let U := factorK H ho d C (T 0) u.withoutR φ
  let p := factorP H ho d u.g u.m (C 0) (T 0) φ
  let S := fun z => fluctStep L P (kids L (nb Z)) w (U z) (p z)
  let J := counter H L d (D 0) v b a φ
  let E := vacuum H L d (D 0) v b a
  let Q := meshQ (H*L) L 1 b D (nextKernel F s L k + transferKernel L d u.w) φ
  let B := if Z ∈ SmA L (nb Z) then ∑ l ∈ Z, subtraction (H*L) v b (D 0) φ Z l else 0
  let V := Extraction.wt w (kids L Z)
  obtain ⟨h₁,h₂⟩ := fluct_lead ho hz P w U p (previous H ho d u.g D u.w φ)
    (fresh H L d u.g C T φ)
    (fun X => ⟨_,left_expansion hs hn he ho k d C (T 0) u hg φ X⟩)
    (single_expansion hs hn he hc ho k u.g u.m hg φ)
    (fun _ hx => left_lead hs hn he hc ho k u hg φ hx)
    (fun _ hx => right_lead hs hn he hc ho k u.g u.m hg φ hz hx)
  have h₂' : Lead (fun z => S z Z) (V * (Q+B)) := by
    have eq := second_sum F s ho hH k hz u.g hw φ
    rw [← show _ = Q+B from eq]
    exact h₂
  have hk (Y : Finset Blk) : ∃ t, Lead (fun z => S z Y) t ∧ (Y = Z → t = V*(Q+B)) := by
    by_cases hy : Y = Z
    · subst Y
      exact ⟨_,h₂',fun _ => rfl⟩
    obtain ⟨t,ht⟩ := h₁ Y
    exact ⟨t,ht,fun e => (hy e).elim⟩
  choose t ht ht' using hk
  have h := Quad.extract_lead L (blockedWeight L (kids L (nb Z)) w)
    (K := S) (k := t) ht (F := J) (f := subtraction (H*L) v b (D 0) φ)
    (counter_lead H L d (D 0) v b a φ) (E := E) (vacuum_data H L d (D 0) v b a)
    (mem_polys.mpr ⟨self_nb Z,hz.1.1⟩)
  rw [ht' Z rfl,Quad.blocked ho hz] at h
  have hid : V*(Q+B)-V*B = second F s L k u Z φ := by
    rw [show V*(Q+B)-V*B = Q*V by ring]
    have hv : V = Complex.exp (-meshPotential (H*L) ∅ b (scalePower L d 2*u.m) (D 0) φ) :=
      weight_total ho hH d u.g u.m (D 0) φ hz.2
    rw [hv]
    rfl
  change Lead _ (V*(Q+B)-V*B) at h
  rw [hid] at h
  simp only [path,if_pos hz,finiteStep,image_kids ho (i := 0) (nb_lev hz.2)]
  exact h

end
end ConformalQFT.Lattice.Mesh.Step
