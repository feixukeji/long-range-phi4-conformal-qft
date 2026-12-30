import ConformalQFT.TwistedOrbit
import ConformalPhi4.Volume.BulkBounds

/-! Directional jets on a twisted quotient. Both fields in a line have
the same monodromy. The directions are tested on every translate. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (along reg reg_pos Pol Supported Activities RootBound)
open JetN
open scoped SchwartzMap Real FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def Direction {a : ℕ} (h : ℝ) (X : Finset (Volume.Site a)) (f : Sm) :=
  twistedField a f ∧ ∀ x : Volume.Grid, Volume.reduce a x ∈ X → C2 x f ≤ h

def JetBd {a : ℕ} (h κ : ℝ) (X : Finset (Volume.Site a)) (u : Sm → ℂ) (b : ℝ) :=
  ∀ φ, twistedField a φ → ∀ f, Direction h X f →
    ContDiff ℝ 9 (Volume.along u φ f) ∧ JetN.Jn 9 (Volume.along u φ f) 0 ≤ b * Volume.reg κ X φ

def Roots {a : ℕ} [NeZero a] (L : ℕ) (h t κ : ℝ) (U : Volume.Activities a) (b c : ℝ) :=
  Volume.Local U ∧ Volume.Supported U ∧ ∃ k z : Volume.Pol a ℝ,
    Volume.Supported k ∧ Volume.Supported z ∧
    Volume.RootBound ((L:ℝ)^5) k b ∧ Volume.RootBound ((L:ℝ)^5) z c ∧
    (∀ X, JetBd h κ X (U X) (k X)) ∧
    ∀ X f, Direction t X f → JetN.Jn 9 (Volume.along (U X) 0 f) 0 ≤ z X

variable {a : ℕ} {X Y : Finset (Volume.Site a)} {h t κ p r : ℝ} {u v : Sm → ℂ} {φ f : Sm}

lemma twisted_zero (a : ℕ) : twistedField a 0 := by
  intro x w
  change (0:ℝ) = _ * 0
  rw [mul_zero]

lemma twisted_line (hp : twistedField a φ) (hf : twistedField a f) (s : ℝ) :
    twistedField a (φ+s • f) := by
  apply add_twisted hp
  intro x w
  change s * DCutoff.eval f _ = _ * (s * DCutoff.eval f x)
  rw [hf,mul_left_comm]

lemma Direction.line (hf : Direction h X f) (hp : twistedField a φ) (s : ℝ) :
    twistedField a (φ+s • f) := twisted_line hp hf.1 s

lemma Direction.subset (hf : Direction h X f) (hy : Y ⊆ X) : Direction h Y f :=
  ⟨hf.1,fun x hx => hf.2 x (hy hx)⟩

lemma Direction.mono (hf : Direction t X f) (ht : t ≤ h) : Direction h X f :=
  ⟨hf.1,fun x hx => (hf.2 x hx).trans ht⟩

def hCost (h κ : ℝ) (X : Finset (Volume.Site a)) (u : Sm → ℂ) :=
  ⨆ φ, ⨆ _ : twistedField a φ, ⨆ f, ⨆ _ : Direction h X f,
    ENNReal.ofReal (Jn 9 (along u φ f) 0 / reg κ X φ)

def zeroCost (t : ℝ) (X : Finset (Volume.Site a)) (u : Sm → ℂ) :=
  ⨆ f, ⨆ _ : Direction t X f, ENNReal.ofReal (Jn 9 (along u 0 f) 0)

def jetCost (h κ : ℝ) (U : Activities a) : Pol a ℝ := fun X => (hCost h κ X (U X)).toReal
def starCost (t : ℝ) (U : Activities a) : Pol a ℝ := fun X => (zeroCost t X (U X)).toReal

lemma JetBd.cost (hu : JetBd h κ X u p) : hCost h κ X u ≤ ENNReal.ofReal p := by
  refine iSup_le fun ψ => iSup_le fun hp => iSup_le fun g => iSup_le fun hg => ?_
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (reg_pos ..)).mpr (hu ψ hp g hg).2)

lemma JetBd.sharpen (hu : JetBd h κ X u p) : JetBd h κ X u (hCost h κ X u).toReal := by
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu.cost
  intro φ hp f hf
  refine ⟨(hu φ hp f hf).1,(div_le_iff₀ (reg_pos ..)).mp ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal ht).mp
    (le_iSup_of_le φ (le_iSup_of_le hp (le_iSup_of_le f (le_iSup_of_le hf le_rfl))))

lemma zeroCost_le (ht : t ≤ h) (X : Finset (Volume.Site a)) (u : Sm → ℂ) (κ : ℝ) :
    zeroCost t X u ≤ hCost h κ X u := by
  refine iSup_le fun f => iSup_le fun hf =>
    le_iSup_of_le 0 (le_iSup_of_le (twisted_zero a) (le_iSup_of_le f (le_iSup_of_le (hf.mono ht) ?_)))
  rw [Volume.reg_zero,div_one]

lemma JetBd.zero (h κ : ℝ) (X : Finset (Volume.Site a)) : JetBd h κ X 0 0 := by
  intro φ _ f _
  change ContDiff ℝ 9 (fun _ : ℝ => (0:ℂ)) ∧ Jn 9 (fun _ => 0) 0 ≤ _
  exact ⟨contDiff_const,by simp⟩

lemma cost_zero (X : Finset (Volume.Site a)) (h κ : ℝ) : hCost h κ X 0 = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using (JetBd.zero h κ X).cost)

lemma jet_supported {U : Activities a} (hu : Supported U) (h κ : ℝ) :
    Supported (jetCost h κ U) := by
  intro X hx
  simp only [jetCost,hu _ hx,cost_zero,ENNReal.toReal_zero]

lemma star_supported {U : Activities a} (hu : Supported U) (t : ℝ) :
    Supported (starCost t U) := by
  intro X hx
  have hz := nonpos_iff_eq_zero.mp ((zeroCost_le le_rfl X 0 0).trans_eq (cost_zero X t 0))
  simp only [starCost,hu _ hx,hz,ENNReal.toReal_zero]

lemma JetBd.mono (hu : JetBd h κ X u p) (he : p ≤ r) : JetBd h κ X u r :=
  fun φ hp f hf => ⟨(hu φ hp f hf).1,(hu φ hp f hf).2.trans
    (mul_le_mul_of_nonneg_right he (reg_pos ..).le)⟩

lemma JetBd.congr (hu : JetBd h κ X u p) (he : ∀ φ, twistedField a φ → u φ = v φ) :
    JetBd h κ X v p := by
  intro φ hp f hf
  have e : along u φ f = along v φ f := funext fun s => he _ (hf.line hp s)
  rw [← e]
  exact hu φ hp f hf

lemma JetBd.smul (hu : JetBd h κ X u p) (z : ℂ) :
    JetBd h κ X (fun ψ => z * u ψ) (‖z‖*p) := by
  intro φ hp f hf
  obtain ⟨hd,hj⟩ := hu φ hp f hf
  refine ⟨contDiff_const.mul hd,?_⟩
  change Jn 9 (fun s => z * along u φ f s) 0 ≤ _
  rw [Jn_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hj (norm_nonneg z)

lemma JetBd.sub (hu : JetBd h κ X u p) (hv : JetBd h κ X v r) :
    JetBd h κ X (fun ψ => u ψ - v ψ) (p+r) := by
  intro φ hp f hf
  obtain ⟨hd,hj⟩ := hu φ hp f hf
  obtain ⟨hd',hj'⟩ := hv φ hp f hf
  exact ⟨hd.sub hd',(Jn_sub_le hd hd' 0).trans (by rw [add_mul]; exact add_le_add hj hj')⟩

lemma JetBd.sum {ι : Type} (S : Finset ι) {u : ι → Sm → ℂ} {B : ι → ℝ}
    (hu : ∀ i ∈ S, JetBd h κ X (u i) (B i)) :
    JetBd h κ X (fun ψ => ∑ i ∈ S, u i ψ) (∑ i ∈ S, B i) := by
  intro φ hp f hf
  have hd := fun i hi => (hu i hi φ hp f hf).1
  refine ⟨ContDiff.sum hd,(Jn_sum_le S hd 0).trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => (hu i hi φ hp f hf).2

end
end ConformalQFT.Lattice.Mesh.Quotient
