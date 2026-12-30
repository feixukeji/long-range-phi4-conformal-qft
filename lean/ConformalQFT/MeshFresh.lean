import ConformalQFT.MeshStep
import ConformalQFT.MeshBorn
import ConformalQFT.MeshTransport

/-! The newly created two-site interaction. Reversing the ordered
pair moves both local terms to the first site. The four-line contraction
is included in the scalar part of the subtraction. -/
namespace ConformalQFT.Lattice.Mesh.Step
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation BMS.Order.Interpolation.Moment
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

variable {L H σ i : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk}

def subtraction (H : ℕ) (v : ℕ → Site → ℝ) (g : ℂ) (c : ℝ) (φ : BMS.Field σ hσ Z)
    (W : Finset Blk) (l : Blk) :=
  if hl : l ∈ Z then meshExtractQ H v g c W (restrictField (Finset.singleton_subset_iff.mpr hl) φ)
  else 0

def localDensity (v : ℕ → Site → ℝ) (c u : ℝ) (z : Site) : ℂ :=
  36 * (v 2 z:ℂ) * (wick4 c u:ℂ) + 48 * (v 3 z:ℂ) * (wick2 c u:ℂ) + 12*(v 4 z:ℂ)

def fee (H : ℕ) (v : ℕ → Site → ℝ) (c : ℝ) (φ : BMS.Field σ hσ Z) (z : Site × Site) :=
  localDensity v c (readSite H φ z.1) (z.1-z.2)

lemma sum_swap (hH : Odd H) (i : ℕ) (Z : Finset Blk) (f : Site × Site → ℂ) :
    (∑ z ∈ pairs H i Z, f z.swap) = ∑ z ∈ pairs H i Z, f z := by
  have hs : ∀ z ∈ pairs H i Z, z.swap ∈ pairs H i Z := by
    intro z hz
    rw [pairs_mem hH,← (pairs_mem hH z).mp hz,pairSupport,pairSupport]
    exact Finset.pair_comm ..
  exact Finset.sum_nbij' Prod.swap Prod.swap hs hs (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

lemma row_density (H i : ℕ) (Z : Finset Blk) (v : ℕ → Site → ℝ)
    (c u : ℝ) (g : ℂ) (x : Site) :
    g^2 * (∑ y ∈ rowSites H i Z x, localDensity v c u (x-y)) / (H:ℂ)^6 =
      (onsite (36*(rowIntegral H i (v 2) Z x:ℂ)*g^2)
        (48*(rowIntegral H i (v 3) Z x:ℂ)*g^2) c u +
        12*g^2*(rowIntegral H i (v 4) Z x:ℂ)) / (H:ℂ)^3 := by
  simp only [localDensity,onsite,rowIntegral,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem fee_total (hH : Odd H) (hz : IsPoly L 1 Z) (v : ℕ → Site → ℝ)
    (c : ℝ) (g : ℂ) (φ : BMS.Field σ hσ Z) :
    g^2 * (∑ z ∈ pairs H 1 Z, fee H v c φ z) / (H:ℂ)^6 =
      if Z ∈ SmA L (nb Z) then ∑ l ∈ Z, subtraction H v g c φ Z l else 0 := by
  split
  · rw [pairs_sum hH hz.2,Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [subtraction,dif_pos hl,meshExtractQ,qVacuum,← add_div,← Finset.sum_add_distrib,
      Finset.mul_sum,Finset.sum_div,Finset.sum_div,hz.2 _ hl]
    refine Finset.sum_congr rfl fun x hx => ?_
    have ht := cb_sub_cube (point_in_cb hH l hx)
    have he : blockValue (restrictField (Finset.singleton_subset_iff.mpr hl) φ) (point H x).ofLp =
        readSite H φ x := by
      rw [blockValue,trace_restrictField _ _ _ _ ht,readSite,
        QEstimate.inside hz ⟨l,hl⟩ (point_in_cb hH l hx)]
    rw [he]
    exact row_density H 1 Z v c (readSite H φ x) g x
  · rename_i h
    have hp : pairs H 1 Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz' =>
      h (mem_SmA.mpr ⟨self_nb _,hz.1,(pairs_small hz').trans (by decide)⟩)
    simp [hp]

lemma born_scaling (ho : Odd L) (d : ℝ) (g : ℂ) (C D : Site → ℝ)
    (f : Site → ℝ) (z : Site × Site) :
    let U := fun y => (L:ℝ)^(2*d) * C y
    (L:ℂ)^6 * (g^2 * (Mesh.born C (fun y => (L:ℝ)^(-(2*d))*D y)
      (fun y => (L:ℝ)^(-d)*f y) z:ℂ)) =
      (scalePower L d 4*g)^2 * (Mesh.born U D f z:ℂ) := by
  intro U
  have hl : (0:ℝ) < L := by exact_mod_cast ho.pos
  let t := (L:ℝ)^(-d)
  have ht : (L:ℝ)^(-(2*d)) = t^2 := by
    unfold t; rw [← Real.rpow_mul_natCast hl.le]; congr 1; push_cast; ring
  have he (y) : C y = t^2*U y := by
    unfold U
    rw [← ht,← mul_assoc,← Real.rpow_add hl,neg_add_cancel,Real.rpow_zero,one_mul]
  have hg : scalePower L d 4 = (L:ℂ)^3 * (t:ℂ)^4 := by
    have hm : (L:ℝ)^(3-(↑(4:ℕ):ℝ)*d) = (L:ℝ)^3 * t^4 := by
      unfold t
      rw [← Real.rpow_mul_natCast hl.le,← Real.rpow_ofNat (L:ℝ) 3,← Real.rpow_add hl]
      congr 1; push_cast; ring
    rw [scalePower,hm]; push_cast; rfl
  simp only [Mesh.born,ht,show (L:ℝ)^(-d) = t from rfl,he (z.1-z.2),Quad.hom_new,hg,
    Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma born_decompose (F : ℝ → ℝ) (s : ℝ) (L k H : ℕ) (φ : BMS.Field σ hσ Z)
    (z : Site × Site) :
    let d := (3-2*s)/2
    let U := fun y => (L:ℝ)^(2*d)*Shell.covariance F s d L k y
    let D := Shell.covariance F s d L (k+1)
    let v := added F s L k
    (Mesh.born U D (readSite H φ) z:ℂ) =
      pairValue H (nextKernel F s L k) D φ z +
        (fee H v (D 0) φ z + fee H v (D 0) φ z.swap)/2 := by
  intro d U D v
  have hu : U (z.2-z.1) = U (z.1-z.2) := by
    rw [← neg_sub]
    exact congrArg (_ * ·) (Shell.block_even ..)
  have hd : D (z.2-z.1) = D (z.1-z.2) := by rw [← neg_sub]; exact Shell.block_even ..
  have hv (j y) : added F s L k j y = U y ^ j - D y ^ j := rfl
  simp only [Mesh.born,pairValue,wickPair,nextKernel,fee,localDensity,v,Prod.fst_swap,Prod.snd_swap,
    hv,hu,hd,created,localPart,Fin.val_zero,Fin.val_one,show (2:Fin 3).val = 2 from rfl]
  push_cast
  ring

theorem fresh_sum (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (hH : Odd H) (k : ℕ)
    (hz : IsPoly L 1 Z) (g : ℂ) (φ : BMS.Field σ hσ Z) :
    let d := (3-2*s)/2
    let C := Shell.covariance F s d L k
    let D := Shell.covariance F s d L (k+1)
    let v := added F s L k
    let b := scalePower L d 4*g
    (∑ X ∈ Quad.index L Z, g^2 * (↑(∑ z ∈ pairs H 0 X,
      Mesh.born C (fun y => (L:ℝ)^(-(2*d))*D y)
        (fun y => (L:ℝ)^(-d)*readSite (H*L) φ y) z : ℝ):ℂ) / (H:ℂ)^6) =
      meshQ (H*L) L 1 b D (nextKernel F s L k) φ +
        (if Z ∈ SmA L (nb Z) then ∑ l ∈ Z, subtraction (H*L) v b (D 0) φ Z l else 0) := by
  intro d C D v b
  let U := fun y => (L:ℝ)^(2*d)*C y
  have hl : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
  let f := readSite (H*L) φ
  let T := fun z => (Mesh.born C (fun y => (L:ℝ)^(-(2*d))*D y)
    (fun y => (L:ℝ)^(-d)*f y) z:ℂ)
  have he : (g^2 * (∑ z ∈ pairs (H*L) 1 Z, T z)) / (H:ℂ)^6 =
      b^2 * (∑ z ∈ pairs (H*L) 1 Z, (Mesh.born U D f z:ℂ)) / ((H*L:ℕ):ℂ)^6 := by
    rw [Nat.cast_mul,mul_pow (H:ℂ) (L:ℂ),mul_comm ((H:ℂ)^6),← div_div]
    congr 1
    rw [eq_div_iff (pow_ne_zero _ hl),mul_comm _ ((L:ℂ)^6),Finset.mul_sum,Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => born_scaling ho d g C D f z
  have hs : ∀ z, (Mesh.born U D f z:ℂ) =
      pairValue (H*L) (nextKernel F s L k) D φ z +
        (fee (H*L) v (D 0) φ z + fee (H*L) v (D 0) φ z.swap)/2 :=
    fun z => born_decompose F s L k _ φ z
  simp only [Complex.ofReal_sum,← Finset.sum_div,← Finset.mul_sum]
  rw [pair_partition ho hH hz T,he,← fee_total (hH.mul ho) hz,meshQ,if_pos hz]
  simp_rw [hs]
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_add_distrib,
    sum_swap (hH.mul ho) 1 Z (fee (H*L) v (D 0) φ)]
  ring

lemma meshQ_add (H L i : ℕ) (g : ℂ) (C : Site → ℝ) (v w : Kernels)
    (φ : BMS.Field σ hσ Z) :
    meshQ H L i g C (v+w) φ = meshQ H L i g C v φ + meshQ H L i g C w φ := by
  have h (z : Site × Site) : pairValue H (v+w) C φ z =
      pairValue H v C φ z + pairValue H w C φ z := by
    simp only [pairValue,wickPair,Pi.add_apply]
    ring
  simp only [meshQ,h,Finset.sum_add_distrib,mul_add,add_div]
  split <;> simp

end
end ConformalQFT.Lattice.Mesh.Step
