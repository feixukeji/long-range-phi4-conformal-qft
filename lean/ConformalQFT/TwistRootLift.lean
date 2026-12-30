import ConformalQFT.TwistRootStep

/-! Transfer both global mesh norms through lifts. The lift is chosen at
the root, so each image is charged once in the whole-space polymer sum. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Lift block rep Pol reg along shortAt rooted_spec lifted lifted_card)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
attribute [local irreducible] System.run Shell.covariance meshPotential

variable {a : ℕ} {h t κ : ℝ} {X : Finset (Volume.Site a)} {f : Volume.Site a → Volume.Grid}

lemma lifted_direction (hx : Lift X f) (hh : 0 ≤ h) {ψ : Sm} (hf : Direction h X ψ) :
    directionNorm 6 (by decide) (X.image (block 0 ∘ f))
      (restrictSmooth 6 (by decide) _ ψ) ≤ h := by
  refine directionNorm_restrict_le ψ hh ?_
  intro x hxm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hxm
  exact hf.2 (f i) (by rwa [hx.sectionOn _ hi])

variable [NeZero a]

lemma lift_cost (hx : Lift X f) (hh : 0 < h) (ht : 0 < t) (κ : ℝ)
    {u : Sm → ℂ} {v : Rem} (hr : ∀ Y, Regular (v Y))
    (he : ∀ φ, twistedField a φ → u φ =
      v (X.image (block 0 ∘ f)) (restrictSmooth 6 (by decide) _ φ)) :
    let Y := X.image (block 0 ∘ f)
    hCost h κ X u ≤ BMS.Order.fieldNorm 10 h κ (v Y) ∧
    zeroCost t X u ≤ BMS.Order.zeroFieldNorm 10 t (v Y) := by
  intro Y
  obtain ⟨V,hV⟩ := hr Y
  have ha {s : ℝ} (hs : 0 < s) (φ) (hp : twistedField a φ) (ψ) (hf : Direction s X ψ) :
      ENNReal.ofReal (JetN.Jn 9 (along u φ ψ) 0) ≤
        BMS.Order.fieldJet 10 s (v Y) (restrictSmooth 6 (by decide) Y φ) := by
    have hj : along u φ ψ = fun r => V (restrictSmooth 6 _ Y φ +
        r • restrictSmooth 6 _ Y ψ) := by
      funext r
      rw [along,he _ (hf.line hp r),hV,map_add,map_smul]
    rw [hj,← hV]
    exact diagonal_ten hs V.smooth _ _ (lifted_direction hx hs.le hf)
  constructor
  · refine iSup_le fun φ => iSup_le fun hp => iSup_le fun ψ => iSup_le fun hf => ?_
    rw [ENNReal.ofReal_div_of_pos (Volume.reg_pos ..),reg_twisted hp hx]
    exact (ENNReal.div_le_div_right (ha hh φ hp ψ hf) _).trans
      (le_iSup (fun θ => BMS.Order.fieldJet 10 h (v Y) θ / ENNReal.ofReal (largeReg κ θ)) _)
  refine iSup_le fun ψ => iSup_le fun hf => ?_
  have hu := ha ht 0 (twisted_zero _) ψ hf
  rw [map_zero] at hu
  exact hu

def shortSum (L : ℕ) (k : Pol a ℝ) (i : Volume.Site a) :=
  ∑ Y ∈ shortAt a (rep i), ((L:ℝ)^5)^Y.card * k Y

def tailSum (L : ℕ) (k : Pol a ℝ) (i : Volume.Site a) :=
  ∑ Y ∈ (shortAt a (rep i)).filter (fun Y => 3 ≤ Y.card), ((L:ℝ)^5)^Y.card * k Y

lemma pinned_sum {L : ℕ} (hl : 1 ≤ L) (i : Volume.Site a)
    {T : Finset (Finset (Volume.Site a))} (ht : T ⊆ shortAt a (rep i))
    {w : Finset (Volume.Site a) → ℝ≥0∞} {n : Finset Blk → ℝ≥0∞}
    (hw : ∀ Y ∈ T, w Y ≤ n (lifted 0 (rep i) Y)) {D : ℝ} (hD : 0 ≤ D)
    (hb : polymerNorm L 0 0 n ≤ ENNReal.ofReal D) :
    (∑ Y ∈ T, ((L:ℝ)^5)^Y.card * (w Y).toReal) ≤ D := by
  have hp := Volume.lifted_pinned (a := a) hl 0 0 (rep i) n
  simp only [zero_mul,Real.rpow_zero,one_mul] at hp
  refine Volume.weighted_real (L := L) (s := T) (u := w) hD ?_
  refine le_trans ?_ (hp.trans hb)
  exact (sum_le_sum (fun Y hy => mul_le_mul_of_nonneg_left (hw Y hy) zero_le)).trans
    (sum_le_sum_of_subset ht)

variable {S : System} {g m : ℝ} {k : ℕ}

lemma three_bulk (S : System) (g m : ℝ) (k : ℕ) {Y : Finset Blk} (hy : 3 ≤ Y.card) :
    bulk S g m k Y = (S.run g m k).R Y := by
  funext ψ
  rw [bulk,Input.activity,Q.weighted_zero hy,zero_add]

theorem short_bounds {U : Volume.Activities a} (hh : 0 < h) (ht : 0 < t)
    (hr : ∀ Y, Regular (bulk S g m k Y))
    (he : ∀ {Y : Finset (Volume.Site a)} {f}, Lift Y f → ∀ φ, twistedField a φ →
      U Y φ = evalBulk S g m k (Y.image (block 0 ∘ f)) φ)
    {D E A : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hb : BMS.Order.globalFieldNorm 10 S.L 0 0 h κ (bulk S g m k) ≤ ENNReal.ofReal D)
    (hz : BMS.Order.globalZeroNorm 10 S.L 0 0 t (bulk S g m k) ≤ ENNReal.ofReal E)
    (hR : BMS.Order.globalFieldNorm 10 S.L 0 0 h κ (S.run g m k).R ≤ ENNReal.ofReal A)
    (i : Volume.Site a) :
    shortSum S.L (jetCost h κ U) i ≤ D ∧ shortSum S.L (starCost t U) i ≤ E ∧
      tailSum S.L (jetCost h κ U) i ≤ A := by
  have hx (Y) (hy : Y ∈ shortAt a (rep i)) :=
    (rooted_spec (Volume.short_spec hy).2.1 (Volume.short_spec hy).2.2).1
  have hcost (Y) (hy : Y ∈ shortAt a (rep i)) :=
    lift_cost (hx Y hy) hh ht κ (u := U Y) hr (he (hx Y hy))
  refine ⟨pinned_sum S.odd.pos i (Subset.refl _) (w := fun Y => hCost h κ Y (U Y))
      (fun Y hy => (hcost Y hy).1) hD hb,
    pinned_sum S.odd.pos i (Subset.refl _) (w := fun Y => zeroCost t Y (U Y))
      (fun Y hy => (hcost Y hy).2) hE hz,
    pinned_sum S.odd.pos i (filter_subset _ _) (w := fun Y => hCost h κ Y (U Y)) ?_ hA hR⟩
  intro Y hy
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hcard := lifted_card (Volume.short_spec hy).2.1 (Volume.short_spec hy).2.2 0
  rw [← three_bulk S g m k (hy'.trans_eq hcard.symm)]
  exact (hcost Y hy).1

end
end ConformalQFT.Lattice.Mesh.Quotient
