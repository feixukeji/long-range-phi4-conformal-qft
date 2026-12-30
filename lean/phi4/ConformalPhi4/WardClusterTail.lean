import ConformalPhi4.WardHoles

/-! 同时交两洞的连通项只能从足够大的集合产生，二阶方向喷射指数衰减。 -/
open Finset
namespace ConformalPhi4.GasLog

open Cluster Polymer Jet Classical
variable {ι : Type*} {T : ι → ι → Prop} {Λ : Finset ι} {D : ℕ}
  {a : Finset ι → ℝ → ℝ} {ζ : Finset ι → ℝ} {θ ρ : ℝ}

lemma sum_meet_le (S : Finset (Finset ι)) (A : Finset ι) (b : Finset ι → ℝ)
    (hb : ∀ Y, 0 ≤ b Y) (hs : ∀ Y ∈ S, ¬ Disjoint A Y) :
    ∑ Y ∈ S, b Y ≤ ∑ x ∈ A, ∑ Y ∈ S.filter (fun Y => x ∈ Y), b Y := by
  simp only [sum_filter]
  rw [sum_comm (s := A)]
  refine sum_le_sum fun Y hy => ?_
  obtain ⟨x,hx,hxy⟩ := not_disjoint_iff.mp (hs Y hy)
  refine le_trans (b := if x ∈ Y then b Y else 0) (by rw [if_pos hxy]) ?_
  exact single_le_sum (f := fun x => if x ∈ Y then b Y else 0) (fun i _ => by split <;> first | exact hb Y | exact le_rfl) hx

variable (h : HypR T Λ D (fun Y s => ((a Y s : ℝ) : ℂ)) ζ θ ρ)
include h

theorem bridge_sum (hθ : 0 ≤ θ) (hD : D * (16/ρ * Real.exp 1) ≤ 1)
    (A B : Finset ι) {d : ℕ} (hd : ∀ Y ∈ bridges T Λ A B, d ≤ 2*Y.card) :
    (2:ℝ)^d * (∑ Y ∈ bridges T Λ A B, 6 * θ * Y.card * (2/ρ)^Y.card) ≤
      A.card * (6 * θ * (16/ρ * Real.exp 1)) := by
  have hp : 0 < ρ := zero_lt_one.trans h.ρ_gt
  let S := bridges T Λ A B
  have hsub : S ⊆ Λ.powerset.filter (Conn T) := filter_subset _ _
  have aux (Y : Finset ι) (hy : Y ∈ S) :
      (2:ℝ)^d * (6 * θ * Y.card * (2/ρ)^Y.card) ≤ 6 * θ * (16/ρ)^Y.card := by
    have h₁ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hd Y hy)
    have h₂ : (Y.card:ℝ) ≤ 2^Y.card := by exact_mod_cast Y.card.lt_two_pow_self.le
    calc _ ≤ 2^(2*Y.card) * (6 * θ * 2^Y.card * (2/ρ)^Y.card) := by gcongr
         _ = 6 * θ * ((2:ℝ)^2 * 2 * (2/ρ))^Y.card := by rw [pow_mul,mul_pow,mul_pow]; ring
         _ = _ := by congr 2; ring
  rw [mul_sum]
  refine (sum_le_sum aux).trans ?_
  rw [← mul_sum]
  have h₁ : ∑ Y ∈ S, (16/ρ)^Y.card ≤ A.card * (16/ρ*Real.exp 1) := by
    refine (sum_meet_le S A (fun Y => (16/ρ)^Y.card) (fun _ => by positivity)
      (fun Y hY => (mem_filter.mp hY).2.1)).trans ?_
    refine le_trans (b := ∑ _x ∈ A, (16/ρ*Real.exp 1)) (sum_le_sum fun x _ => ?_) ?_
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
        (fun _ _ _ => by positivity)).trans
        (sum_conn_le h.symm h.deg (by positivity) hD x)
    · rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 6*θ)).trans_eq (by ring)

/-- 对数比值的二阶喷射，d 可取两洞间格距的下界。 -/
theorem crossLog_decay (ha : ∀ Z, ¬ Conn T Z → ∀ s, a Z s = 0)
    (hθ : 0 ≤ θ) (hD : D * (16/ρ * Real.exp 1) ≤ 1)
    (A B : Finset ι) {d : ℕ} (hd : ∀ Y ∈ bridges T Λ A B, d ≤ 2*Y.card) :
    let f := fun s : ℝ => (crossLog T Λ (fun Y => a Y s) A B : ℂ)
    D2at f 0 ∧ J f 0 ≤ A.card * (6 * θ * (16/ρ * Real.exp 1)) / 2^d := by
  obtain ⟨hs,hb⟩ := crossLog_jet h ha A B
  refine ⟨hs,(le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (bridge_sum h hθ hD A B hd)

end ConformalPhi4.GasLog
