import ConformalQFT.TwistedLinear

/-! Bounds for the scalar and mark after one shell. The scalar
increment is at most the mass of the incoming mark. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory ProbabilityTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj At Supported Pol Activities Local Carries reg down nextRegion regionAt block)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] Dg Volume.fibreLoss System.run Shell.covariance meshPotential
  JetMass forward direct principal principalUnit seed

def bill (D : Finset Blk) (T A B M d c : ℝ) :=
  (if D = center then d/4 else T*(1+A*M)*d) + (2*T*A + T*A*B)*M*(d+c)

lemma bill_pos {D : Finset Blk} {T A B M d c : ℝ}
    (ht : 0 < T) (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M) (hd : 0 < d) (hc : 0 ≤ c) :
    0 < bill D T A B M d c := by
  unfold bill; split <;> positivity

lemma bill_mono {D : Finset Blk} {T A B M d c B' M' c' : ℝ}
    (ht : 0 ≤ T) (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hb' : B ≤ B') (hm' : M ≤ M') (hc' : c ≤ c') :
    bill D T A B M d c ≤ bill D T A B' M' d c' := by
  have := hb.trans hb'
  have := hm.trans hm'
  unfold bill
  split <;> gcongr

variable {a : ℕ} [NeZero a] {d M T δ θ A R : ℝ}
    {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {S : System} [NeZero S.L] {g m : ℝ} {k : ℕ} {ha : Odd a}
    {j : Sm → ℝ} {D : Finset Blk}

omit [NeZero a] in
lemma center_at {W : Activities a} (hh : Carries W center) : At 0 W := by
  have he : Volume.residue a (block 0 0) = 0 := funext fun _ => Int.cast_zero
  exact he ▸ hh _ (mem_singleton_self _)

lemma restore (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hθ : θ ∈ Set.Ioc (0:ℝ) 1)
    (hcost : δ*θ*price S.L 1 + ((S.L:ℝ)^5)*(2^9*(10*δ)) ≤ 1/16)
    (hk : 0 ≤ S.κ)
    (hh : (S.stage g (k+1)).h ≤ 2*(S.stage g k).h)
    (hsingle : JetMass S.L (2*(S.stage g k).h) S.κ
      (singleUnit S g m (k+1) a - principalUnit S g m k a)
      (((S.L:ℝ)^5) * (2^9*(10*δ))))
    (hv : Single (S.stage g (k+1)).h (fun i φ => weights S g m (k+1) a φ i))
    {w : Pol a ℝ} (hw : Volume.RootBound ((S.L:ℝ)^5) w (δ*θ))
    (hu : ∀ Y, JetBd (S.stage g (k+1)).h S.κ Y (torus hs S g m (k+1) ha Y) (w Y)) :
    JetMass S.L (S.stage g (k+1)).h S.κ
      (seed hs S g m (k+1) ha center 0 - principalUnit S g m k a) (1/16) := by
  have hp : δ*θ ∈ Set.Ioc (0:ℝ) 1 := ⟨mul_pos hδ.1 hθ.1,
    (mul_le_of_le_one_right hδ.1.le hθ.2).trans hδ.2⟩
  have hz := unit_saving hs hv hk hw hp hu
  have he := add hz (reduce hsingle hh le_rfl)
  rw [sub_add_sub_cancel] at he
  exact enlarge he hcost

lemma pay (hL : 1 < S.L) (hh : 0 < (S.stage g k).h) (ht : 0 < T)
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hfee : δ*T ≤ 1/16)
    (hr : (S.stage g (k+1)).h ≤ 2*(S.stage g k).h)
    (hu : responseBounds hs S g m k ha δ T)
    (hi : ∀ φ, twistedField a φ → ∀ Y : Finset (Volume.Site (a*S.L)), Integrable
      (fun ζ => reg (3*S.κ) Y (down S.L S.ε φ + ζ)) (shell hs S k ha))
    (hunit : JetMass S.L (S.stage g (k+1)).h S.κ
      (seed hs S g m (k+1) ha center 0 - principalUnit S g m k a) (1/16))
    (hD : IsPoly S.L 0 D) (hj : Atomic D j M)
    (hA : 0 ≤ A) (hM : M ≤ R) (hv : Var[j;shell hs S k ha] ≤ A*M^2)
    (hseed : JetMass S.L (S.stage g k).h (2*S.κ)
      (seed hs S g m k (ha.mul S.odd) D 0) (price S.L D.card))
    {p : PairData (a*S.L)} (hl : Local p.2) (hsup : Supported p.2) (hcar : Carries p.2 D)
    (hd : 0 < d) (hw : JetMass S.L (S.stage g k).h (2*S.κ) p.2 d)
    (hgain : At 0 p.2 → ‖projectValue hs S k ha p.2‖ ≤ d ∧
      JetMass S.L (2*(S.stage g k).h) S.κ
        (principal hs S g m k ha p.2 - projectValue hs S k ha p.2 • principalUnit S g m k a) (d/8)) :
    let u := transfer hs S g m k ha D j p
    ‖u.1-p.1‖ ≤ d ∧ JetMass S.L (S.stage g (k+1)).h S.κ u.2
      (bill D T (expCost A R) (price S.L D.card) M d ‖p.1‖) := by
  let E := expCost A R
  have hE : 0 < E := expCost_pos _ _
  have hm := hj.nonneg
  obtain ⟨hga,hz⟩ := hj.shell_gaussian hs S k ha
  obtain ⟨r,hc,he,_⟩ := source_envelope hj hga hz hA hM hv
  have he' (ζ) : ‖exponent j ζ‖ ≤ (1+E*M)*r ζ := by
    have h := norm_add_le (error j ζ) 1
    rw [show error j ζ = exponent j ζ - 1 from rfl,sub_add_cancel,norm_one] at h
    exact h.trans (by rw [add_mul,one_mul,add_comm]; exact add_le_add (hc.lower ζ) (he ζ))
  obtain ⟨x,hx⟩ := hD.1.1
  have hco := hu _ hl hsup _ (hcar x hx) d hd hw
  have hs₁ := hco (1+E*M) (by positivity) _ hj.exponent_meas ⟨r,hc,he'⟩
  have hs₂ := hco (E*M) (by positivity) _ hj.error_meas ⟨r,hc,he⟩
  have hp := price_pos S.odd.pos D.card
  have hloc := seed_local hs (torus_local S g m k hs (ha.mul S.odd)) D 0
  have hsu := hu _ hloc (seed_supported hs hL hD _) _ (seed_carries hs _ _ x hx)
    _ hp hseed (E*M) (by positivity) _ hj.error_meas ⟨r,hc,he⟩
  refine scalar_step hs hj hd.le ht.le hE.le hp.le
    (reduce hs₁.2.2 hr le_rfl) (reduce hsu.2.2 hr le_rfl) ?_
  intro hcenter
  obtain ⟨hα,hmain⟩ := hgain (center_at (hcenter ▸ hcar))
  have hdiff := source_correction hs hj hd.le ht.le hδ hfee
    (direct_split hs hj hi hl hd.le (size hw S.odd.pos hh.le hl)) hs₁.1 hs₂.2.1 hE.le
  exact ⟨hα,centered_cost (reduce hmain hr le_rfl) hunit hα (reduce hdiff hr le_rfl)⟩

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
