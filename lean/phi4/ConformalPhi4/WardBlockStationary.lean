import ConformalPhi4.WardBlockRotateMark

/-! Move the translation through the shell integrals. The displacement scales by the reciprocal block size. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp FluctuationLaw
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
local instance (priority := high) stationaryEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L] {φ ψ : Sm} {t : Grid}

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  [NeZero P.L]
variable {u : E3} {G H : Sm → ℂ}

def Covaries (a : ℕ) (u : E3) (G H : Sm → ℂ) : Prop :=
  ∀ ψ ∈ periodicSet a, G (shiftSmooth u ψ) = H ψ

omit [NeZero a] [NeZero P.L] in
lemma Covaries.shell (ha : 3 ≤ a) (h : Covaries (a*P.L) u G H) (A : D.Dynamics P ε) :
    Covaries a ((P.L:ℝ)⁻¹ • u)
      (integrate P.L (scalingDimension ε) (lawAt A a) G)
      (integrate P.L (scalingDimension ε) (lawAt A a) H) := by
  intro ψ hp
  have hl : (P.L:ℝ) ≠ 0 := (zero_lt_one.trans P.L1).ne'
  unfold integrate
  rw [← shift_shell (lawAt_spec A a) u]
  refine integral_congr_ae ?_
  filter_upwards [(lawAt_spec A a).2.2.2.2] with ζ hz
  rw [side_shell ha,← Nat.cast_mul] at hz
  have ht := h _ (down_add_periodic hp hz ε)
  rw [shift_add] at ht
  unfold blend
  rw [pow_one]
  have he := down_shift P.odd.pos ε ((P.L:ℝ)⁻¹ • u) ψ
  rw [smul_inv_smul₀ hl] at he
  change G (down P.L ε _ + _) = H (down P.L ε _ + _)
  rw [he]; exact ht

omit [NeZero P.L] in
lemma Covaries.run_eq (A : D.Dynamics P ε) (q l : ℕ)
    (h : Covaries (sideAt P.L q l) u G H) : run A q l G = run A q l H := by
  induction l generalizing u G H with
  | zero =>
    have h₀ : shiftSmooth u 0 = 0 := by ext; rfl
    have he := h _ (periodic_zero _)
    rw [h₀] at he; exact he
  | succ l ih =>
    have ha := (show 3 ≤ q+3 by omega).trans (sideAt_ge P.odd.pos q l)
    exact ih (Covaries.shell ha h A)

omit [NeZero a] in
lemma Covaries.cancel {c : ℂ} (hc : c ≠ 0) {F F' : Sm → ℂ}
    (h : Covaries a u G H)
    (h₁ : ∀ ψ ∈ periodicSet a, G ψ = c * F ψ) (h₂ : ∀ ψ ∈ periodicSet a, H ψ = c * F' ψ) :
    Covaries a u F F' := by
  intro ψ hp
  apply mul_left_cancel₀ hc
  rw [← h₁ _ (shift_per hp _),← h₂ _ hp,h _ hp]

variable (hc : A.Critical g m) (ha : 29 ≤ a)
    (room : MarkRoom A) (he : P.A*ε ≤ P.cL)

include hc ha room he in
lemma covary_zero (n : ℕ)
    (h : Covaries (a*P.L) u (density₀ (a*P.L) A g m n) (density₀ (a*P.L) A g m n)) :
    Covaries a ((P.L:ℝ)⁻¹ • u) (density₀ a A g m (n+1)) (density₀ a A g m (n+1)) :=
  (Covaries.shell (by omega : 3 ≤ a) h A).cancel
    (show vacuum a A g m n ≠ 0 from Slice.total_ne _)
    (fun _ hp => density₀_step ha hc n room.triple he hp)
    (fun _ hp => density₀_step ha hc n room.triple he hp)

include hc ha room he in
lemma covary_one (n : ℕ) {v w : Activities (a*P.L)} (hv : Rooted A v) (hw : Rooted A w)
    (h : Covaries (a*P.L) u (density₁ (a*P.L) A g m n 0 v) (density₁ (a*P.L) A g m n 0 w)) :
    Covaries a ((P.L:ℝ)⁻¹ • u) (density₁ a A g m (n+1) 0 (torusOne a A g m n 0 v))
      (density₁ a A g m (n+1) 0 (torusOne a A g m n 0 w)) := by
  have e (v : Activities (a*P.L)) (hv : Rooted A v) (ψ) (hp : ψ ∈ periodicSet a) :
      integrate P.L (scalingDimension ε) (lawAt A a) (density₁ (a*P.L) A g m n 0 v) ψ =
        vacuum a A g m n * density₁ a A g m (n+1) 0 (torusOne a A g m n 0 v) ψ := by
    obtain ⟨_,ht⟩ := hv.2
    have h := density₁_step ha hc n room.triple he hp hv.control (located_zero ∅).1
      (supports_nothing _) ht
    rw [next_zero,gain_zero,one_mul] at h
    exact h
  exact (Covaries.shell (by omega : 3 ≤ a) h A).cancel
    (show vacuum a A g m n ≠ 0 from Slice.total_ne _) (e v hv) (e w hw)

include hc ha room he in
theorem cascade_covariant (k i : ℕ) {v w : Activities (longSide P.L a i)}
    (hv : Rooted A v) (hw : Rooted A w)
    (h₀ : Covaries (longSide P.L a i) u (density₀ (longSide P.L a i) A g m k) (density₀ (longSide P.L a i) A g m k))
    (h₁ : Covaries (longSide P.L a i) u (density₁ _ A g m k 0 v) (density₁ _ A g m k 0 w)) :
    let t := ((P.L:ℝ)^i)⁻¹ • u
    Covaries a t (density₀ a A g m (k+i)) (density₀ a A g m (k+i)) ∧
    Covaries a t (density₁ a A g m (k+i) 0 (cascade A g m a i k v))
      (density₁ a A g m (k+i) 0 (cascade A g m a i k w)) := by
  induction i generalizing k u with
  | zero =>
    simp only [pow_zero,inv_one,one_smul]
    exact ⟨h₀,h₁⟩
  | succ i ih =>
    have ha' := ha.trans (longSide_ge P a i)
    have h := ih (k+1) (hv.step hc ha' room he k) (hw.step hc ha' room he k)
      (covary_zero hc ha' room he k h₀) (covary_one hc ha' room he k hv hw h₁)
    simpa only [smul_smul,← mul_inv,pow_succ,cascade,show k+(i+1) = k+1+i by omega] using h

end
end ConformalPhi4.Volume
