import ConformalPhi4.UV.Statement
import ConformalPhi4.TheoremDCutoff

/-! 在比较块长时可统一使用某一奇数的幂。共同裸参数下无需末步插值，
因为每个粗截断已经是细截断族的子列。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC
namespace DCutoff
variable {L k n m q : ℕ} {D : DCutoff} {Δ g μ : ℝ} {ν ν' : Measure (Field R3)}

lemma side_pow (L k n q : ℕ) : side (L^k) n q = side L (k*n) q := by
  rw [side,side,Nat.cast_pow,pow_mul]

theorem gaussian_pow {γ : Measure Sm} :
    D.Gaussian Δ (L^k) n q γ ↔ D.Gaussian Δ L (k*n) q γ := by
  simp only [Gaussian,side_pow,Nat.cast_pow,pow_mul]

theorem cut_pow :
    D.IsCut Δ g μ (L^k) n m q ν ↔ D.IsCut Δ g μ L (k*n) (k*m) q ν := by
  simp only [IsCut,side_pow,gaussian_pow,Nat.cast_pow,pow_mul,mul_add]

theorem IsLimit.power (h : D.IsLimit Δ g μ L ν) (hk : 0 < k) :
    D.IsLimit Δ g μ (L^k) ν := by
  obtain ⟨c,v,hc,hv,hp,hl⟩ := h
  refine ⟨fun n m => c (k*n) (k*m),fun n m => v (k*n) (k*m),
    fun n m q => cut_pow.mpr (hc _ _ _),fun n m => hv _ _,hp,fun G => ?_⟩
  have h₁ : Tendsto (fun p : ℕ × ℕ => (k*p.1,k*p.2)) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ =>
      ⟨Nat.le_mul_of_pos_left _ hk,Nat.le_mul_of_pos_left _ hk⟩) tendsto_id
  exact (hl G).comp h₁

theorem IsLimit.of_common_power {M j : ℕ} (h : D.IsLimit Δ g μ L ν)
    (h' : D.IsLimit Δ g μ M ν') (hk : 0 < k) (hj : 0 < j) (he : L^k = M^j) :
    ν = ν' := by
  have hc := h.power hk
  rw [he] at hc
  exact hc.unique (h'.power hj)

end DCutoff

theorem UV.Reference.power {L k : ℕ} {D : DCutoff} {Δ : ℝ} {ν : UV.Law}
    (h : UV.Reference D L Δ ν) (hk : 0 < k) : UV.Reference D (L^k) Δ ν := by
  obtain ⟨h₁,h₂,h₃,g₁,g₂,μ,h₄,h₅,h₆⟩ := h
  exact ⟨h₁,h₂,h₃,g₁,g₂,μ,h₄,h₅,fun g hg => (h₆ g hg).power hk⟩

end ConformalPhi4.Flow.FC
