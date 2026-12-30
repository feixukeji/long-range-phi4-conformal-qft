import ConformalPhi4.Volume.Colours
import ConformalPhi4.Volume.Plans

/-! Multiplicative coordinates of the three B1 regulators on smooth fields. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

inductive Mode | large | fluct | joint

def G (σ : ℕ) (κ : ℝ) (φ : Sm) (x : Blk) :=
  Real.exp (κ * ∑ b ∈ (mi σ).filter (fun b => b ≠ 0), qI x (pa b) φ)

def Freg (σ : ℕ) (κ α : ℝ) (ζ : Sm) (x : Blk) :=
  G σ κ ζ x * Real.exp (α * qI x LinearMap.id ζ)

def Mode.reg (r : Mode) (σ : ℕ) (κ α : ℝ) (ψ ζ : Sm) (x : Blk) : ℝ :=
  match r with
  | .large => G σ κ (ζ+ψ) x
  | .fluct => Freg σ κ α ζ x
  | .joint => G σ κ (ζ+ψ) x * G σ κ ψ x * Freg σ κ α ζ x

def Mode.cost (r : Mode) (σ : ℕ) (κ : ℝ) (ψ : Sm) (x : Blk) : ℝ :=
  match r with
  | .large => G σ (2*κ) ψ x
  | .fluct => 1
  | .joint => G σ (3*κ) ψ x

variable {σ : ℕ} {κ α : ℝ} {ψ ζ : Sm} {x : Blk}

lemma Mode.reg_pos (r : Mode) (σ : ℕ) (κ α : ℝ) (ψ ζ : Sm) (x : Blk) :
    0 < r.reg σ κ α ψ ζ x := by
  cases r <;> simp only [reg,Freg,G] <;> positivity

lemma Mode.cost_pos (r : Mode) (σ : ℕ) (κ : ℝ) (ψ : Sm) (x : Blk) :
    0 < r.cost σ κ ψ x := by
  cases r <;> simp only [cost,G] <;> positivity

lemma Mode.reg_pow (r : Mode) (σ : ℕ) (κ α : ℝ) (ψ ζ : Sm) (x : Blk) :
    r.reg σ κ α ψ ζ x ^ (27:ℕ) = r.reg σ (27*κ) (27*α) ψ ζ x := by
  cases r <;> simp only [reg,Freg,G,mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat,mul_assoc]

lemma Mode.cost_pow (r : Mode) (σ : ℕ) (κ : ℝ) (ψ : Sm) (x : Blk) :
    r.cost σ κ ψ x ^ (27:ℕ) = r.cost σ (27*κ) ψ x := by
  cases r <;> simp only [cost,G,one_pow,← Real.exp_nat_mul,Nat.cast_ofNat]
  all_goals congr 1; ring

local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

variable {β : Type*} [MeasurableSpace β] {u : β → Sm}

lemma Reads.q (h : Reads x u) :
    Measurable fun t => qI x LinearMap.id (u t) := by
  simp_rw [← smoothL2_norm_sq]
  exact h.block.norm.pow_const _

lemma Reads.G (h : Reads x u) (σ : ℕ) (κ : ℝ) :
    Measurable fun t => Volume.G σ κ (u t) x := by
  refine (measurable_const.mul (Finset.measurable_sum _ fun b _ => ?_)).exp
  exact (h.jet b).q

lemma Mode.meas (r : Mode) (σ : ℕ) (κ α : ℝ) (ψ : Sm) (h : Reads x u) :
    Measurable fun t => r.reg σ κ α ψ (u t) x := by
  have h' : Reads x (fun t => u t + ψ) := fun y hy => (h y hy).add_const _
  have hv : Measurable fun t => Freg σ κ α (u t) x :=
    (h.G σ κ).mul (measurable_const.mul h.q).exp
  cases r with
  | large => exact h'.G σ κ
  | fluct => exact hv
  | joint => exact ((h'.G σ κ).mul_const _).mul hv

lemma fluct_prod (hσ : 2 ≤ σ) (κ α : ℝ) (ζ : Sm) (Y : Finset Blk) :
    fluctReg κ α (restrictSmooth σ hσ Y ζ) = ∏ x ∈ Y, Freg σ κ α ζ x := by
  rw [fluctReg,largeReg_restrictSmooth,massEnergy_restrictSmooth,mul_sum,Real.exp_sum,
    ← prod_mul_distrib]; rfl

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε}

def Strong (A : D.Dynamics P ε) (κ κ' : ℝ) : Prop :=
  ∃ B K H : ℝ, LocalEstimates N.K₁ K P.Kv B P.A κ κ' P.c (1/8) H
    6 P.L (by decide) ε (D.center P.L ε) 0 A.J.D A.J.M

theorem Boosted.strong {r : ℝ} (h : Boosted P r) (D : DCutoff) :
    ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ A : D.Dynamics P e, Strong A (r*P.κ) (r*P.κ') := by
  obtain ⟨K,B,H,e,he,h⟩ := h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)] with ε hε he' A
  exact ⟨B,K,H,h ε ⟨hε,le_of_lt he'⟩ _ A.S.range A.J.D A.J.M⟩

theorem Strong.bound {κ' : ℝ} (H : Strong A κ κ') (r : Mode) (ψ : Sm)
    (Y : Finset Blk) (hy : ∀ x ∈ Y, x.lev = 0) :
    let α := fluctuationStrength P.L ε κ'
    let f := fun ζ => ∏ x ∈ Y, r.reg 6 κ α ψ ζ x
    Integrable f A.J.M.P ∧ (∫ ζ, f ζ ∂A.J.M.P) ≤
      2 ^ Y.card * ∏ x ∈ Y, r.cost 6 κ ψ x := by
  obtain ⟨_,_,_,h⟩ := H
  obtain ⟨h₁,h₂,h₃,b₁,b₂,b₃⟩ := h.regulator Y 0 hy (restrictSmooth 6 (by decide) Y ψ)
  cases r with
  | large =>
    simp only [← map_add,largeReg_restrictSmooth] at h₁ b₁
    exact ⟨h₁,b₁⟩
  | fluct =>
    simp only [fluct_prod] at h₂ b₂
    simp only [Mode.cost,prod_const_one,mul_one]
    exact ⟨h₂,b₂⟩
  | joint =>
    simp only [jointReg,← map_add,fluct_prod,largeReg_restrictSmooth,← prod_mul_distrib] at h₃ b₃
    exact ⟨h₃,b₃⟩

end
end ConformalPhi4.Volume
