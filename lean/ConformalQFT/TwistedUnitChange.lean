import ConformalQFT.TwistedScaleMark

/-! Returning the projected scalar to the new unit costs a small
change of the potential and a nonempty family at the anchor. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Adj At Supported Pol Activities Slice RootBound small diskRate shiftBlock reg along)
open Cluster Polymer Extraction Reblock Ins
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] Dg Volume.fibreLoss System.run Shell.covariance meshPotential meshExtract
local instance (priority := high) unitChangeEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {h κ R δ : ℝ}
    {v : Sm → Volume.Site a → ℂ} {F : Sm → Finset (Volume.Site a) → Volume.Site a → ℂ}

lemma replace_one (hd : Disk h κ R v F) (hR : 1 < R) (i : Volume.Site a) :
    JetBd h κ {i} (fun φ => shiftBlock a v F (fun _ => 1) φ i - Complex.exp (v φ i)) (diskRate R) := by
  intro φ hp f hf
  let u := fun t : ℝ => v (φ+t • f) i
  let s := fun (_ : Unit) (t : ℝ) =>
    ∑ W ∈ (small a).filter (fun W => i ∈ W), F (φ+t • f) W i
  have hu : ContDiff ℝ 9 u := hd.1 φ f i
  have hs (_ : Unit) : ContDiff ℝ 9 (s ()) := ContDiff.sum fun W _ => hd.2.1 φ f W i
  have hz (z : Unit → ℂ) (hz : ∀ w ∈ ({()} : Finset Unit), ‖z w‖ ≤ 2*R) :
      Jn 9 (fun t => Complex.exp (Jet.lin {()} u s z t)) 0 ≤ 4 * reg κ {i} φ := by
    have hb := (hd.2.2 (fun _ => z ()) (fun _ _ => hz () (mem_singleton_self _)) i φ hp f hf).2
    simpa only [Jet.lin,sum_singleton,shiftBlock,u,s,mul_sum] using! hb
  have he (z : Unit → ℂ) (hz : ∀ i, ‖z i‖ ≤ R) (k : Unit) (_ : k ∈ ({()} : Finset Unit)) :
      ‖Jet.par {()} (fun _ : Unit => 0) (fun _ _ => 1) z k‖ ≤ 2*R := by
    simp only [Jet.par,sum_singleton,mul_one,zero_add]
    linarith [hz ()]
  have ht := Jn_alt_exp hu (K := ({()} : Finset Unit)) (s := s) (fun _ _ => hs ())
    {()} (fun _ => 0) (fun _ _ => 1) hR hz he
  have ht' : Jn 9 (fun t => Complex.exp (u t) * (Complex.exp (s () t)-1)) 0 ≤
      10 * (4 * reg κ {i} φ) * (2/R) := by
    simpa only [Jet.lin,sum_singleton,prod_singleton,zero_mul,add_zero,one_mul,
      card_singleton,pow_one,show ((9:ℕ):ℝ)+1 = 10 by norm_num] using ht
  have heq : along (fun φ => shiftBlock a v F (fun _ => 1) φ i - Complex.exp (v φ i)) φ f =
      fun t => Complex.exp (u t) * (Complex.exp (s () t)-1) := by
    funext t
    simp only [along,shiftBlock,u,s,one_mul,Complex.exp_add,mul_sub,mul_one]
  rw [heq]
  refine ⟨hu.cexp.mul ((hs ()).cexp.sub contDiff_const),ht'.trans ?_⟩
  have h₁ := Volume.rate_bound hR (n := 1) (m := 1) le_rfl (by decide)
  rw [pow_one,pow_one,pow_one] at h₁
  exact le_trans (le_of_eq (by ring : 10 * (4 * reg κ {i} φ) * (2/R) =
    10 * 4 * (2/R) * reg κ {i} φ)) (mul_le_mul_of_nonneg_right h₁ (Volume.reg_pos ..).le)

lemma return_unit (hd : Disk h κ R v F) (hR : 1 < R)
    (hr : diskRate R ≤ δ) (i : Volume.Site a) {z : ℂ} (hz : ‖z‖ ≤ 2) (hz' : ‖z-1‖ ≤ δ*2) :
    JetBd h κ {i} (fun φ => z * shiftBlock a v F (fun _ => 1) φ i -
      Complex.exp (v φ i)) (10*δ) := by
  have he : JetBd h κ {i} (fun φ => Complex.exp (v φ i)) 4 := by
    refine (hd.2.2 (fun _ => 0) (fun _ _ => by rw [norm_zero]; linarith) i).congr ?_
    intro φ _; simp [shiftBlock]
  have ht : JetBd h κ {i} (fun φ =>
        z*(shiftBlock a v F (fun _ => 1) φ i - Complex.exp (v φ i)) +
        (z-1)*Complex.exp (v φ i)) (‖z‖*diskRate R + ‖z-1‖*4) :=
    plus ((replace_one hd hR i).smul z) (he.smul (z-1))
  refine (ht.mono (r := 10*δ) ?_).congr ?_
  · linarith [mul_le_mul hz hr (rate_pos hR) zero_le_two]
  intro φ _; ring

variable {S : System} [NeZero S.L] {g m : ℝ}

theorem single_change (k : ℕ) (ha : 29 ≤ a)
    (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (Volume.offset z)) (S.P k) (S.P k))
    (hu : S.Tuned g m) (hh : 0 < h) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (hR : 1 < R) (hr : diskRate R ≤ δ)
    (hst : Counterterm.Stable (hσ := (by decide : 2 ≤ 6))
      10 (depth S k*S.L) S.L false h κ R (coupling S g m k) (scaledMass S g m k)
      (C S (k+1) 0) (counter S g m k))
    (hz : ∀ l : Blk, l.lev = 1 → ‖∑ W ∈ sm S.L l, localZero S g m k W l‖ ≤ δ/2)
    (hc : ∀ φ, twistedField a φ → (slice S g m k a φ).coarse = weights S g m (k+1) a φ) :
    JetMass S.L (2*h) κ (singleUnit S g m (k+1) a - principalUnit S g m k a)
      (((S.L:ℝ)^5) * (2^9*(10*δ))) := by
  let i : Volume.Site a := 0
  have hd := disk k ha ht hu hh hst
  have hv := vacuum_cost k ha ht hu hδ hz {i}
  simp only [card_singleton,pow_one] at hv
  have he : JetBd h κ {i}
      (fun φ => weights S g m (k+1) a φ i - (slice S g m k a φ).grouped i) (10*δ) := by
    refine (return_unit hd hR hr i hv.1 hv.2).congr ?_
    intro φ hφ
    have h₁ : (slice S g m k a φ).vac = (slice S g m k a 0).vac := by
      funext u; simp only [Slice.vac,slice]
    rw [← hc φ hφ,Slice.coarse,h₁,vacuumFactor,prod_singleton,newW,shiftBlock,
      grouped S g m k hφ,Complex.exp_add,Complex.exp_sum]
    simp only [one_mul,factor_eq]
    rfl
  let b := 2^9*(10*δ)
  have hb : 0 ≤ b := by have := hδ.1; unfold b; positivity
  refine ⟨fun X => if X = {i} then b else 0,fun _ => ite_nonneg hb le_rfl,?_,fun X => ?_⟩
  · simp [mul_ite,b]
  by_cases hx : X = {i}
  · subst X
    have e : (singleUnit S g m (k+1) a - principalUnit S g m k a) {i} =
        fun φ => weights S g m (k+1) a φ i - (slice S g m k a φ).grouped i := by
      funext φ; simp [singleUnit,principalUnit,i]
    rw [e]
    simpa only [ite_true] using! he.enlarge le_rfl
  have e : (singleUnit S g m (k+1) a - principalUnit S g m k a) X = 0 := by
    funext φ; simp [singleUnit,principalUnit,show X ≠ {0} from hx]
  rw [e]
  simpa only [if_neg hx] using! zero (2*h) κ X

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
