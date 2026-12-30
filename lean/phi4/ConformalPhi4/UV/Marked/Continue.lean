import ConformalPhi4.UV.Marked.DoubleEst

/-! 不再加入外源时，可从任意正层开始做常数投影。
得到的余项界与裸层到起始层之间的步数无关。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Classical Fld
attribute [local irreducible] Dg

variable {L i j : ℕ} {Ω : ℕ → Finset Pos} {x₀ : Blk} {u : Sm}
  {F : Fld Sm L} {B : Bulk F} {κ p R lam K M₁ M a β C₁ ρ τ Cp ν c b : ℝ}

def Represents (B : Bulk F) (Ω : ℕ → Finset Pos) (x₀ : Blk) (M₁ : ℝ)
    (i : ℕ) (u : Sm) (c b : ℝ) :=
  ∃ w ω, Bulk.InsF F Ω x₀ M₁ i w ω b ∧
    ∀ φ, B.ZZ Ω B.V i (u+φ) = B.InsZ Ω B.V x₀ i w φ + c * B.ZZ Ω B.V i φ

structure Control (B : Bulk F) (M₁ : ℝ) : Prop where
  flow : B.IsFlow
  bounds : ∃ κ p R lam K M a β τ Cp ν, B.Est κ p R ∧ B.EstT lam K ∧ 2 < R ∧
    SmallI2 L κ (2 ^ Dg L) p (Bulk.ρR R) M₁ M a β ∧
    Bulk.SmallIns L R lam K M₁ β (1/2) Cp τ ν ∧
    ∃ C₁ ρ, Bulk.SmallEnd L C₁ M₁ β ρ ∧ ∀ Λ, B.Reg C₁ Λ 0

theorem advance (hB : B.IsFlow) (hE : B.Est κ p R) (ht : B.EstT lam K)
    (hR : 2 < R) (hs : SmallI2 L κ (2 ^ Dg L) p (Bulk.ρR R) M₁ M a β)
    (hp : Bulk.SmallIns L R lam K M₁ β (1/2) Cp τ ν)
    (h : Levels L Ω) (hx : x₀ ∈ act Ω 0) (hy : yv L Ω x₀ i ∈ mg L Ω i)
    (hb : 0 < b) {w : Finset Blk → Sm → ℝ} {ω : Finset Blk → ℝ}
    (hw : Bulk.InsF F Ω x₀ M₁ i w ω b) :
    (∃ ω', Bulk.InsF F Ω x₀ M₁ (i+1) (B.wS Ω B.V x₀ i (ν/b) w) ω' ((1/2)*b)) ∧
    |B.dc Ω x₀ i w| ≤ 2^16 * b := by
  have he : ν/b*b = ν := div_mul_cancel₀ _ hb.ne'
  obtain ⟨⟨ω',hw'⟩,hd⟩ := Bulk.step_contract (V0 := B.V) hB hE ht hR h hs hp.β_nonneg hx
    (div_pos hp.ν_pos hb) hp.τ_pos hw hy (by rw [he]; exact hp.hD) hp.hDβ
  refine ⟨⟨ω',hw'.mono ?_⟩,hd⟩
  rw [he]
  have hh (d : ℝ) : d / (τ * (ν/b)) = d / (τ*ν) * b := by
    have := hp.τ_pos; have := hp.ν_pos; field_simp
  rw [hh,← add_mul]
  exact mul_le_mul_of_nonneg_right hp.hθ hb.le

theorem Represents.next (hu : Represents B Ω x₀ M₁ i u c b)
    (hc : Control B M₁) (h : Levels L Ω) (hx : x₀ ∈ act Ω 0)
    (hy : yv L Ω x₀ i ∈ mg L Ω i) (hb : 0 < b) :
    ∃ d, |d| ≤ 2^16 * b ∧ Represents B Ω x₀ M₁ (i+1) u (d+c) ((1/2)*b) := by
  obtain ⟨κ,p,R,lam,K,M,a,β,τ,Cp,ν,hE,ht,hR,hs,hp,_⟩ := hc.bounds
  obtain ⟨w,ω,hw,he⟩ := hu
  obtain ⟨⟨ω',hw'⟩,hd⟩ := advance hc.flow hE ht hR hs hp h hx hy hb hw
  refine ⟨_,hd,_,_,hw',fun φ => ?_⟩
  have hn := hs.s156.κ_nonneg
  have hf := hs.s156.p_nonneg
  have hz := Bulk.one_step hc.flow hE hn hf hR h B.nice_V (fun _ _ => rfl) i
  have hi := Bulk.InsZ_int hc.flow hE hn hf hR h B.nice_V (fun _ _ => rfl) hw φ
  have hj := Bulk.ZZ_int hc.flow hE hn hf hR h B.nice_V (fun _ _ => rfl) i φ
  have hh := Bulk.ins_plain hc.flow hE hn hf hR h hx B.nice_V (fun _ _ => rfl)
    (div_pos hp.ν_pos hb) hw φ
  have ht' (z : Sm) : B.ZZ Ω B.V i (z+(u+φ)) =
      B.InsZ Ω B.V x₀ i w (z+φ) + c * B.ZZ Ω B.V i (z+φ) := by
    rw [add_left_comm,he]
  have hpos : 0 < B.cE Ω i := prod_pos fun _ _ => Real.exp_pos _
  apply mul_left_cancel₀ hpos.ne'
  rw [← hz]
  simp_rw [ht']
  rw [integral_add hi (hj.const_mul _),integral_const_mul,hh,hz,
    Bulk.ins_extract h hx hy]
  ring

theorem Represents.at_end (hu : Represents B Ω x₀ M₁ i u c b)
    (hc : Control B M₁) (h : Levels L Ω) (hx : x₀ ∈ act Ω 0) (hi : 1 ≤ i) :
    |B.ZZ Ω B.V i (u+0) / B.ZZ Ω B.V i 0 - c| ≤ b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hE,_,hR,hs,_,_,_,hS,hz⟩ := hc.bounds
  obtain ⟨w,ω,hw,he⟩ := hu
  obtain ⟨hp,hh⟩ := Bulk.InsZ_end hc.flow hE hR h hs hS hx B.nice_V hi hw (hz _)
  rw [he,add_div,mul_div_cancel_right₀ _ hp.ne',add_sub_cancel_right,
    abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hh

theorem Represents.tail (hu : Represents B Ω x₀ M₁ i u c b)
    (hc : Control B M₁) (h : Levels L Ω) (hx : x₀ ∈ act Ω 0)
    (hi : 1 ≤ i) (hij : i ≤ j) (hy : yv L Ω x₀ j ∈ act Ω j) (hb : 0 < b) :
    |B.ZZ Ω B.V j u / B.ZZ Ω B.V j 0 - c| ≤ 2^17 * b := by
  induction hij using Nat.decreasingInduction generalizing c b with
  | self =>
    have hh := hu.at_end hc h hx hi
    rw [add_zero] at hh
    exact hh.trans (le_mul_of_one_le_left hb.le (by norm_num))
  | of_succ i hij ih =>
    have hmg := (yv_act_iff h hx i).mp (yv_down h hx hy _ hij)
    obtain ⟨d,hd,hu'⟩ := hu.next hc h hx hmg hb
    have hh := ih hu' (by omega) (by positivity)
    refine (abs_sub_le _ (d+c) _).trans ?_
    rw [add_sub_cancel_right]
    linarith only [hh,hd]

theorem Represents.iterate (hu : Represents B Ω x₀ M₁ i u c b)
    (hc : Control B M₁) (h : Levels L Ω) (hx : x₀ ∈ act Ω 0)
    (hy : yv L Ω x₀ j ∈ act Ω j) (hb : 0 < b) (d : ℕ) (hd : i+d ≤ j) :
    ∃ c', Represents B Ω x₀ M₁ (i+d) u c' ((1/2)^d * b) := by
  induction d with
  | zero => exact ⟨c,by simpa⟩
  | succ d ih =>
    obtain ⟨c',hu'⟩ := ih (by omega)
    have hmg := (yv_act_iff h hx (i+d)).mp (yv_down h hx hy _ hd)
    obtain ⟨a,_,ht⟩ := hu'.next hc h hx hmg (by positivity)
    rw [pow_succ',mul_assoc]
    exact ⟨_,ht⟩

end
end ConformalPhi4.Flow.FC.UV.Marked
