import ConformalPhi4.Point.GroupVector

/-! 把收集看作背景 K 的函数。沿单个根方向的一次系数就是已用的
交洞标记。这在任意背景和任意有限盒中成立。 -/
open Finset
namespace ConformalPhi4.Point.Labels
noncomputable section
open BMS Polymer Extraction Ins Volume Classical
set_option maxHeartbeats 1600000
variable {τ : Type} {T : τ → τ → Prop} {x : τ} {B : Finset τ}
  {v : τ → ℂ} {K w : Finset τ → ℂ}

def collect (T : τ → τ → Prop) (B : Finset τ) (v : τ → ℂ)
    (K : Finset τ → ℂ) (X : Finset τ) := unitA T X v K B X

lemma collect_at (T : τ → τ → Prop) (v : τ → ℂ) (K : Finset τ → ℂ) (hx : x ∈ B) :
    At x (collect T B v K) :=
  fun X hn => by_contra fun h => hn (Fill.unit_contains h hx)

lemma collect_diff (T : τ → τ → Prop) (B : Finset τ) (v : τ → ℂ) (K : Finset τ → ℂ)
    (hw : At x w) : At x (collect T B v (K+w) - collect T B v K) := by
  intro X hx
  rw [Pi.sub_apply,sub_eq_zero,collect,collect]
  refine Fill.unit_congr (fun _ _ => rfl) ?_ B
  intro Y hy
  rw [Pi.add_apply,hw _ (fun h => hx (hy h)),add_zero]

lemma collect_small (T : τ → τ → Prop) (v : τ → ℂ) (K : Finset τ → ℂ)
    {Λ : Finset τ} (hB : B ⊆ Λ) :
    insertOne T Λ v K (collect T B v K) = insertOne T Λ v K (unitA T Λ v K B) := by
  refine sum_congr rfl fun X hx => ?_
  rw [Fill.unit_local (mem_powerset.mp hx)]; rfl

variable (hr : ∀ i, T i i) (hs : ∀ i j, T i j → T j i)
include hr hs

lemma collect_gas {Λ : Finset τ} (hB : B ⊆ Λ) (v : τ → ℂ) (K : Finset τ → ℂ) :
    insertOne T Λ v K (collect T B v K) = gasOn T Λ v K := by
  rw [collect_small T v K hB]
  exact (gas_unit hr hs hB v K).symm

lemma collect_contact {Λ : Finset τ} (hB : B ⊆ Λ) (v : τ → ℂ) (K w : Finset τ → ℂ) :
    insertOne T Λ v K w = insertTwo T Λ v K (collect T B v K) w +
      insertOne T Λ v K (Fill.joinAt T B v K w) := by
  rw [Fill.contact_split hr hs hB v K w]
  refine congrArg (· + _) ?_
  refine sum_congr rfl fun Y hY => congrArg (_ * ·) (sum_congr rfl fun X hX => ?_)
  rw [Fill.unit_local (mem_powerset.mp (mem_filter.mp hX).1)]
  rfl

theorem collect_linear (B : Finset τ) (v : τ → ℂ) (K : Finset τ → ℂ) (hw : At x w) :
    collect T B v (K+w) - collect T B v K = Fill.joinAt T B v K w := by
  funext X
  refine Fill.insertion_ext (v := v) (K := K) hr (fun Λ => ?_) X
  by_cases hb : B ⊆ Λ
  swap
  · refine sum_congr rfl fun Y hy => ?_
    have hn : ¬B ⊆ Y := fun h => hb (h.trans (mem_powerset.mp hy))
    have hu (L : Finset τ → ℂ) : collect T B v L Y = 0 :=
      by_contra fun h => hn (Fill.unit_contains h)
    have hj : Fill.joinAt T B v K w Y = 0 := by_contra fun h => hn (Fill.join_contains h)
    rw [Pi.sub_apply,hu,hu,hj,sub_zero]
  let u := collect T B v (K+w) - collect T B v K
  have hu : At x u := collect_diff T B v K hw
  have h₁ := collect_gas hr hs hb v (K+w)
  have h₂ := collect_gas hr hs hb v K
  have h₃ := collect_contact hr hs hb v K w
  have h₄ := gas_add hr hs Λ v K hw
  have h₅ := insert_add hr hs Λ v K (collect T B v K) hw
  rw [Fill.pair_comm hs] at h₅
  have h₆ := insert_add hr hs Λ v K u hw
  rw [pair_touch _ _ _ hw hu (hr x),add_zero] at h₆
  have h₇ : insertOne T Λ v (K+w) u = insertOne T Λ v (K+w) (collect T B v (K+w)) -
      insertOne T Λ v (K+w) (collect T B v K) := by
    simp only [insertOne,u,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [h₁,h₅,h₂,h₄,h₃,h₆] at h₇
  exact h₇.trans (by abel)

theorem collect_scale (B : Finset τ) (v : τ → ℂ) (K : Finset τ → ℂ) (hw : At x w) (z : ℂ) :
    collect T B v (K+z • w) - collect T B v K = z • (collect T B v (K+w) - collect T B v K) := by
  have hz : At x (z • w) := fun X h => by rw [Pi.smul_apply,hw X h,smul_zero]
  rw [collect_linear hr hs _ _ _ hz,collect_linear hr hs _ _ _ hw]
  funext X
  rw [Pi.smul_apply,smul_eq_mul,Fill.joinAt,Fill.joinAt,mul_sum]
  exact sum_congr rfl fun Y _ => by split <;> simp [mul_assoc]

end
end ConformalPhi4.Point.Labels
