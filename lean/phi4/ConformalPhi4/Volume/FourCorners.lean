import ConformalPhi4.Volume.Admissibility

/-! Verification of admissibility and local growth at all four corners. -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Classical

variable {a : ℕ} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} {j : E3 → ℝ}

lemma Controlled.sub {κ : ℝ} {f k : Activities a}
    (hf : Controlled κ f) (hk : Controlled κ k) : Controlled κ (f-k) :=
  ⟨fun X => Subring.sub_mem _ (hf.1 X) (hk.1 X),fun X => (hf.2 X).sub (hk.2 X)⟩

def sourceCost (A : D.Dynamics P ε) (a : ℕ) (j : E3 → ℝ) (ζ : Sm) :=
  1 + ‖normalized (lawAt A a) j ζ‖

theorem sourceCost_moments (A : D.Dynamics P ε) (a : ℕ) (hj : Ward1.BC j) :
    HasPowers (lawAt A a) (sourceCost A a j) :=
  ⟨fun _ => add_nonneg zero_le_one (norm_nonneg _),source_powers (lawAt_spec A a) hj⟩

variable [NeZero a] [NeZero P.L] {w w' : Activities (a*P.L)}
    (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ)
    (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)
    (hw : Controlled (2*P.κ) w) (hw' : Controlled (2*P.κ) w')
    (hj : Ward1.BC j) (hs : SupportsSource a P.L w j)

def noiseK (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) :=
  inNoise (L := P.L) ε φ (torusK A g m n (a*P.L))

include ha h H he

theorem bulk_product (j : E3 → ℝ) : ProductInput a A (sourceCost A a j) (noiseK a A g m n) :=
  ((torusK_controlled h n H he (a := a*P.L)
    (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))).mono
    (by linarith [P.κp] : P.κ ≤ 2*P.κ)).unweighted
    (fun _ => le_add_of_nonneg_right (norm_nonneg _))

include hw hj hs

theorem marked_product :
    ProductInput a A (sourceCost A a j) (noiseK a A g m n + fun φ => weighted A a j φ w) :=
  (bulk_product ha h n H he j).add (hw.with_source hj hs
    (fun _ => le_add_of_nonneg_left zero_le_one))

theorem torusOne_controlled : Controlled P.κ (torusOne a A g m n j w) :=
  ((marked_product ha h n H he hw hj hs).output ha h n H he (sourceCost_moments A a hj)).sub
    (torusK_controlled h (n+1) H he ha)

include hw'

theorem four_admissible {φ : Sm} (hp : φ ∈ periodicSet a) :
    let s := actual a A g m n φ
    let K := noiseK a A g m n φ
    let k := weighted A a j φ w
    let l := inNoise (L := P.L) ε φ w'
    s.Admissible (lawAt A a) K ∧ s.Admissible (lawAt A a) (K+k) ∧
    s.Admissible (lawAt A a) (K+l) ∧ s.Admissible (lawAt A a) (K+k+l) := by
  have h₀ := bulk_product ha h n H he j
  have h₁ := marked_product ha h n H he hw hj hs
  have h₂ := hw'.unweighted (A := A) (r := sourceCost A a j)
    (fun _ => le_add_of_nonneg_right (norm_nonneg _))
  have hr := sourceCost_moments A a hj
  exact ⟨h₀.admissible ha h n H hr hp,h₁.admissible ha h n H hr hp,
    (h₀.add h₂).admissible ha h n H hr hp,(h₁.add h₂).admissible ha h n H hr hp⟩

theorem torusMerge_controlled : Controlled P.κ (torusMerge a A g m n j w w') := by
  have h₀ := bulk_product ha h n H he j
  have h₁ := marked_product ha h n H he hw hj hs
  have h₂ := hw'.unweighted (A := A) (r := sourceCost A a j)
    (fun _ => le_add_of_nonneg_right (norm_nonneg _))
  have hr := sourceCost_moments A a hj
  exact ((((h₁.add h₂).output ha h n H he hr).sub (h₁.output ha h n H he hr)).sub
    ((h₀.add h₂).output ha h n H he hr)).add (h₀.output ha h n H he hr)

theorem actual_pair_integral {φ : Sm} (hp : φ ∈ periodicSet a)
    {x y : Site (a*P.L)} (hx : At x w) (hy : At y w') :
    let s := actual a A g m n φ
    let K := noiseK a A g m n φ
    let k := weighted A a j φ w
    let l := inNoise (L := P.L) ε φ w'
    (∫ ζ, Pair s.fine K k l ζ ∂lawAt A a) =
      s.total * (Pair (siteWeight a A g m (n+1) φ) (s.output (lawAt A a) K)
        (s.linear (lawAt A a) K k) (s.linear (lawAt A a) K l) +
        Marked (siteWeight a A g m (n+1) φ) (s.output (lawAt A a) K)
        (s.joint (lawAt A a) K k l)) := by
  intro s K k l
  have hk : At x k := by
    intro Y hY
    funext ζ
    simp only [k,weighted,Pi.mul_apply,inNoise,hx Y hY,Pi.zero_apply,mul_zero]
  have hl : At y l := by
    intro Y hY
    funext ζ
    simp only [l,inNoise,hy Y hY,Pi.zero_apply]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := four_admissible ha h n H he hw hw' hj hs hp
  rw [← actual_coarse ha h n hp]
  exact Slice.step_pair (by omega) (by exact_mod_cast P.L1) (lawAt_spec A a)
    (actual_local n A g m φ) h₀ hk hl h₁ h₂ h₃

end
end ConformalPhi4.Volume
