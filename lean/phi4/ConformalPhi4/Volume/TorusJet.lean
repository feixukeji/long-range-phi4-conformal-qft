import ConformalPhi4.Volume.MarkIteration
import ConformalPhi4.Volume.FluctSum

/-! Directional nine-jets on periodic smooth fields. The directional
test is local, in all representatives of a site. -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Cluster Polymer JetN Classical

variable {a : ℕ} {h κ b c : ℝ} {X Y : Finset (Site a)} {φ f : Sm} {u v : Sm → ℂ}

def Direction (h : ℝ) (X : Finset (Site a)) (f : Sm) :=
  f ∈ periodicSet a ∧ ∀ x : Grid, reduce a x ∈ X → C2 x f ≤ h

def along (u : Sm → ℂ) (φ f : Sm) (t : ℝ) := u (φ + t • f)

def JetBd (h κ : ℝ) (X : Finset (Site a)) (u : Sm → ℂ) (b : ℝ) :=
  ∀ φ ∈ periodicSet a, ∀ f, Direction h X f →
    ContDiff ℝ 9 (along u φ f) ∧ Jn 9 (along u φ f) 0 ≤ b * reg κ X φ

def hCost (h κ : ℝ) (X : Finset (Site a)) (u : Sm → ℂ) :=
  ⨆ φ ∈ periodicSet a, ⨆ f, ⨆ _ : Direction h X f,
    ENNReal.ofReal (Jn 9 (along u φ f) 0 / reg κ X φ)

def zeroCost (t : ℝ) (X : Finset (Site a)) (u : Sm → ℂ) :=
  ⨆ f, ⨆ _ : Direction t X f, ENNReal.ofReal (Jn 9 (along u 0 f) 0)

lemma periodic_zero (a : ℕ) : (0 : Sm) ∈ periodicSet a := fun _ _ => rfl

lemma Direction.zero (hh : 0 ≤ h) (X : Finset (Site a)) : Direction h X 0 :=
  ⟨periodic_zero _,fun _ _ => by simpa⟩

lemma Direction.subset (hf : Direction h X f) (hs : Y ⊆ X) : Direction h Y f :=
  ⟨hf.1,fun x hx => hf.2 x (hs hx)⟩

lemma Direction.line (hf : Direction h X f) (hp : φ ∈ periodicSet a) (t : ℝ) :
    φ + t • f ∈ periodicSet a :=
  fun x z => congrArg₂ (· + ·) (hp x z) (congrArg (t * ·) (hf.1 x z))

lemma JetBd.at_time (hu : JetBd h κ X u b) (hp : φ ∈ periodicSet a)
    (hf : Direction h X f) (t : ℝ) :
    Jn 9 (along u φ f) t ≤ b * reg κ X (φ+t • f) := by
  have he := Jn_shift 9 (along u φ f) t 0
  rw [add_zero] at he
  rw [← he]
  have ha := (hu _ (hf.line hp t) f hf).2
  unfold along at ha
  simpa only [along,Function.comp_apply,add_smul,add_assoc] using ha

lemma JetBd.cost (hu : JetBd h κ X u b) : hCost h κ X u ≤ ENNReal.ofReal b := by
  refine iSup_le fun ψ => iSup_le fun hp => iSup_le fun g => iSup_le fun hg => ?_
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (reg_pos ..)).mpr (hu ψ hp g hg).2)

lemma JetBd.growth (hh : 0 ≤ h) (hb : 0 ≤ b) (hu : JetBd h κ X u b) : Growth κ X u := by
  refine ⟨b,hb,fun ψ hp => ?_⟩
  exact (show ‖u ψ‖ ≤ Jn 9 (along u ψ 0) 0 from by
    simpa only [along,zero_smul,add_zero] using norm_le_Jn 9 (along u ψ 0) 0).trans
      (hu ψ hp 0 (Direction.zero hh X)).2

lemma reg_zero (X : Finset (Site a)) (κ : ℝ) : reg κ X 0 = 1 := by
  simp [reg,siteG,G,qI]

lemma zeroCost_le {t : ℝ} (ht : t ≤ h) (X : Finset (Site a)) (u : Sm → ℂ) (κ : ℝ) :
    zeroCost t X u ≤ hCost h κ X u := by
  refine iSup_le fun f => iSup_le fun hf => ?_
  have h' : Direction h X f := ⟨hf.1,fun x hx => (hf.2 x hx).trans ht⟩
  refine le_iSup_of_le 0 (le_iSup_of_le (periodic_zero _) (le_iSup_of_le f (le_iSup_of_le h' ?_)))
  rw [reg_zero,div_one]

lemma JetBd.zero (h κ : ℝ) (X : Finset (Site a)) : JetBd h κ X 0 0 := by
  intro φ _ f _
  change ContDiff ℝ 9 (fun _ : ℝ => (0:ℂ)) ∧ Jn 9 (fun _ => 0) 0 ≤ _
  exact ⟨contDiff_const,by simp⟩

lemma JetBd.mono (hu : JetBd h κ X u b) (he : b ≤ c) : JetBd h κ X u c :=
  fun φ hp f hf => ⟨(hu φ hp f hf).1,(hu φ hp f hf).2.trans
    (mul_le_mul_of_nonneg_right he (reg_pos ..).le)⟩

lemma JetBd.smul (hu : JetBd h κ X u b) (z : ℂ) : JetBd h κ X (fun ψ => z * u ψ) (‖z‖*b) := by
  intro φ hp f hf
  obtain ⟨hd,hj⟩ := hu φ hp f hf
  refine ⟨contDiff_const.mul hd,?_⟩
  change Jn 9 (fun t => z * along u φ f t) 0 ≤ _
  rw [Jn_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hj (norm_nonneg z)

lemma JetBd.sub (hu : JetBd h κ X u b) (hv : JetBd h κ X v c) :
    JetBd h κ X (fun ψ => u ψ - v ψ) (b+c) := by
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
  rw [sum_mul]
  exact sum_le_sum fun i hi => (hu i hi φ hp f hf).2

lemma JetBd.mul (hu : JetBd h κ X u b) (hv : JetBd h κ Y v c) (hd : Disjoint X Y) :
    JetBd h κ (X ∪ Y) (fun ψ => u ψ * v ψ) (b*c) := by
  intro φ hp f hf
  obtain ⟨hd₁,h₁⟩ := hu φ hp f (hf.subset subset_union_left)
  obtain ⟨hd₂,h₂⟩ := hv φ hp f (hf.subset subset_union_right)
  refine ⟨hd₁.mul hd₂,(Jn_mul_le hd₁ hd₂ 0).trans ?_⟩
  rw [reg,prod_union hd,mul_mul_mul_comm b c]
  exact mul_le_mul h₁ h₂ (Jn_nonneg ..) ((Jn_nonneg ..).trans h₁)

lemma JetBd.prod (S : Finset (Finset (Site a))) (hd : PW (Apart Adj) id S)
    {u : Activities a} {B : Pol a ℝ} (hu : ∀ X ∈ S, JetBd h κ X (u X) (B X)) :
    JetBd h κ (U S) (fun ψ => ∏ X ∈ S, u X ψ) (∏ X ∈ S, B X) := by
  intro φ hp f hf
  have hr (X) (hx : X ∈ S) := hu X hx φ hp f (hf.subset
    (fun _ hi => mem_U.mpr ⟨X,hx,hi⟩))
  have hs := fun X hx => (hr X hx).1
  refine ⟨contDiff_prod hs,(Jn_prod_le S hs 0).trans ?_⟩
  rw [reg_U hd,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Jn_nonneg ..) (fun X hx => (hr X hx).2)

end
end ConformalPhi4.Volume
