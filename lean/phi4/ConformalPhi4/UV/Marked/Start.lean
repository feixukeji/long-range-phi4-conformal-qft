import ConformalPhi4.UV.Marked.Bill

/-! §4 的移位单位，采用两倍的大场调节子。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset Ins Polymer Extraction Fld ActBound Classical
attribute [local irreducible] Dg
variable {L i n : ℕ} {Ω : ℕ → Finset Pos} {x₀ : Blk} {Z X : Finset Blk}
  {F : Fld Sm L} {s : SD} {u : Sm} {K : ℝ}

def twice (F : Fld Sm L) : Fld Sm L :=
  { F with
    Q := fun x φ => F.Q x φ + F.Q x φ
    Q_nonneg := fun x φ => add_nonneg (F.Q_nonneg x φ) (F.Q_nonneg x φ)
    Q_cvx := fun x => (F.Q_cvx x).add (F.Q_cvx x)
    Q_loc := fun x φ ψ h => by rw [F.Q_loc x φ ψ h]
    Q_meas := fun x => (F.Q_meas x).add (F.Q_meas x) }

lemma shifted_bd {a : Sm → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : F.Bd X a b)
    (hs : ∀ x ∈ X, ∀ ψ, F.Q x (u+ψ) ≤ 2*F.Q x u + 2*F.Q x ψ)
    (hu : ∑ x ∈ X, F.Q x u ≤ K) :
    (twice F).Bd X (fun ψ => a (u+ψ)) (Real.exp (2*K) * b) := by
  refine ⟨⟨fun φ ψ hh => h.1.loc _ _ (fun x hx => ?_),
    h.1.meas.comp (measurable_const.add measurable_id),fun ψ T => ?_⟩,fun φ f hf => ?_⟩
  · rw [add_sub_add_left_eq_sub]; exact hh x hx
  · simpa only [add_assoc] using h.1.sm (u+ψ) T
  have hh := h.2 (u+φ) f hf
  simp only [add_assoc] at hh
  refine hh.trans ?_
  rw [mul_comm (Real.exp _),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hb
  simp only [G,← Real.exp_sum,← Real.exp_add,Real.exp_le_exp]
  refine (sum_le_sum fun x hx => hs x hx φ).trans ?_
  simp only [twice,two_mul,sum_add_distrib]
  exact add_le_add (add_le_add hu hu) le_rfl

lemma q_add (P : CPar) (ho : Odd L) (x : Blk) (u ψ : Sm) :
    let F := fld P L ho
    F.Q x (u+ψ) ≤ 2*F.Q x u + 2*F.Q x ψ := by
  let F := fld P L ho
  have he (φ : Sm) : F.Q x ((2:ℝ) • φ) = 2^2 * F.Q x φ := by
    simp only [F,fld,qI_smul,← mul_sum,mul_left_comm]
  have hh := (F.Q_cvx x).2 (Set.mem_univ ((2:ℝ) • u)) (Set.mem_univ ((2:ℝ) • ψ))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [smul_smul,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul,one_smul,he,he,
    smul_eq_mul,smul_eq_mul] at hh
  change F.Q x (u+ψ) ≤ _
  exact hh.trans_eq (by change _ = 2*F.Q x u + 2*F.Q x ψ; ring)

variable (v : VB s)

lemma unit_off (hz : Z ⊆ tl s.L Ω i) (hne : Z.Nonempty)
    (hx : X ∉ polys (tl s.L Ω i)) :
    shiftedUnit v Ω i Z u X = 0 := by
  funext φ
  unfold shiftedUnit Bulk.unitF unitA
  apply sum_eq_zero
  intro 𝒜 h𝒜
  obtain ⟨ht,he⟩ := mem_filter.mp h𝒜
  obtain ⟨hu,_⟩ := mem_fams.mp (mem_filter.mp ht).1
  exfalso
  apply hx
  rw [← he]
  exact mem_polys.mpr ⟨union_subset hz (Ins.U_sub hu),hne.mono subset_union_left⟩

lemma unit_conn (h : Levels s.L Ω) (hz : Conn (Tch s.L) Z) (hx : ¬ Conn (Tch s.L) X) :
    shiftedUnit v Ω i Z u X = 0 := by
  funext φ
  rw [shiftedUnit,Bulk.unitF_split,if_neg (fun he : X = Z => hx (he.symm ▸ hz)),zero_add]
  exact sum_eq_zero fun 𝒜 h𝒜 => mul_eq_zero_of_right _
    (cf_conn (g := fun Y => v.B.Kv Ω v.B.V i Y (u+φ))
      (fun Y hy => by rw [Bulk.Kv_conn h i Y hy]; rfl) hz hx h𝒜)

theorem shifted_ins (h : Levels s.L Ω) (hβ : 0 ≤ v.β) (hi : 1 ≤ i)
    (ha : Z ⊆ act Ω i) (hz : Conn (Tch s.L) Z) (x₀ : Blk)
    (hu : ∀ X ⊆ tl s.L Ω i, ∑ x ∈ X, (fld v.P s.L s.odd).Q x u ≤ K) :
    ∃ ω, Bulk.InsF (twice (fld v.P s.L s.odd)) Ω x₀ v.M₁ i (shiftedUnit v Ω i Z u) ω
      (Real.exp (2*K) * unitPrice v Z.card) := by
  let a := Real.exp (2*K)
  let b := bill v Ω i Z
  have hb := bill_nn v Ω i Z
  have hl : ∀ x ∈ Z, 1 ≤ x.lev := fun _ hx => hi.trans (mem_act.mp (ha hx)).1.ge
  refine ⟨fun X => a*b X,⟨fun X => mul_nonneg (Real.exp_pos _).le (hb X),
    fun X hx => ?_,fun X x hx h0 _ => ?_,?_⟩,
    fun X hx _ => shifted_bd (hb X) (bill_bound v h hi ha X)
      (fun x _ ψ => q_add v.P s.odd x u ψ) (hu X (mem_polys.mp hx).1),
    fun X hx => unit_off v (fun _ hy => mem_tl.mpr (Or.inr (ha hy))) hz.1 hx,
    fun X hx => unit_conn v h hz hx⟩
  · have hc : cn s.L Ω i (costs v Ω i) Z X = 0 :=
      sum_eq_zero fun _ h𝒜 => mul_eq_zero_of_right _
        (cf_conn (g := costs v Ω i) (fun _ hn => ks_zero hn) hz hx h𝒜)
    unfold b
    rw [bill,if_neg (fun he : X = Z => hx (he.symm ▸ hz)),hc,add_zero,mul_zero]
  · have hc : cn s.L Ω i (costs v Ω i) Z X = 0 :=
      cn_lev0 (fun _ hY _ hx hx0 => ks_lev0' h v.sm hY hx hx0) hl hx h0
    have hn : X ≠ Z := by rintro rfl; have := hl _ hx; omega
    unfold b
    rw [bill,if_neg hn,hc,add_zero,mul_zero]
  simp_rw [mul_left_comm (gw _ _) a]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (bill_sum v h hβ ha _) (Real.exp_pos _).le

end
end ConformalPhi4.Flow.FC.UV.Marked
