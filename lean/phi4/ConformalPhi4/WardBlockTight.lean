import ConformalPhi4.WardBlockTorusRadius

/-! Summability of shells uniformly in the period. -/
open Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics.Frame
local instance (priority := high) indexSumEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable {a M : ℕ} [NeZero a] {b : ℝ}

def shellWeight (M : ℕ) (b : ℝ) (n : ℕ) :=
  ((25:ℝ)*(M+1))^3 * b * ((↑(n+1:ℕ):ℝ)^3 * ((2:ℝ)⁻¹)^(n+1))*2

lemma sum_weight (M : ℕ) (b : ℝ) : Summable (shellWeight M b) :=
  (((summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one 3 (r := (2:ℝ)⁻¹) (by norm_num))).mul_left _).mul_right _

lemma shell_cap (M : ℕ) {i : Site a} {n : ℕ} (hi : shellIndex a M i / 2 ≤ n) :
    i ∈ chart a ((8*n+10)*(M+1)) := by
  exact near_mono (Nat.mul_le_mul_right _ (by omega)) (shellIndex_spec M i)

lemma shell_card (a M n : ℕ) [NeZero a] :
    ((univ : Finset (Site a)).filter (fun i => shellIndex a M i / 2 = n)).card ≤
      (25*(M+1)*(n+1))^3 := by
  have h : (univ.filter (fun i => shellIndex a M i / 2 = n)) ⊆ chart a ((8*n+10)*(M+1)) :=
    fun _ hi => shell_cap M (mem_filter.mp hi).2.le
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [card_box]
  exact Nat.pow_le_pow_left (by nlinarith) _

lemma shell_sum (hb : 0 ≤ b) (F : Site a → ℂ)
    (h : ∀ i, 2^shellIndex a M i * ‖F i‖ ≤ b) :
    (∑ i, 2^(shellIndex a M i / 2) * ‖F i‖) ≤ ∑' n, shellWeight M b n := by
  let d := fun i => shellIndex a M i / 2
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image d) (g := d)
    (fun _ hi => mem_image_of_mem _ hi)]
  refine le_trans (sum_le_sum fun n _ => ?_)
    ((sum_weight M b).sum_le_tsum _ (fun _ _ => by unfold shellWeight; positivity))
  let U := univ.filter (fun i => d i = n)
  have hx : (U.card:ℝ) ≤ (25*((M:ℝ)+1)*((n:ℝ)+1))^3 := by exact_mod_cast shell_card a M n
  refine le_trans (sum_le_sum (g := fun _ => b / 2^n) fun i hi => ?_) ?_
  · have he : d i = n := (mem_filter.mp hi).2
    change 2^d i * _ ≤ _
    rw [he,le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
      (show n+n ≤ shellIndex a M i by unfold d at he; omega)) (norm_nonneg _)).trans (h i)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ b / 2^n)).trans_eq ?_
  simp only [shellWeight,Nat.cast_add,Nat.cast_one,inv_pow,pow_succ]
  field_simp

lemma site_limit {a : ℕ → ℕ} [∀ q, NeZero (a q)]
    (ha : Tendsto a atTop atTop) (F : ∀ q, Site (a q) → ℝ) (f : Grid → ℝ)
    (hb : 0 ≤ b) (h : ∀ᶠ q in atTop, ∀ i, 2^shellIndex (a q) M i * ‖F q i‖ ≤ b)
    (hp : ∀ z, Tendsto (fun q => F q (reduce (a q) z)) atTop (𝓝 (f z))) :
    Tendsto (fun q => ∑ i, F q i) atTop (𝓝 (∑' z, f z)) := by
  have hi (S : Finset Grid) (_ : ∀ _ ∈ S, True) :
      ∀ᶠ q in atTop, Set.InjOn (reduce (a q)) S := by
    obtain ⟨r,hr⟩ := (grid_exhaustion.eventually (eventually_ge_atTop S)).exists
    filter_upwards [ha.eventually (eventually_ge_atTop (2*r+2))] with q hq x hx y hy he
    exact (unchart_eq hq (hr hx)).symm.trans ((congrArg _ he).trans (unchart_eq hq (hr hy)))
  have hB : ∀ᶠ q in atTop, (∑ i, 2^(shellIndex (a q) M i / 2) * ‖(F q i:ℂ)‖) ≤
      ∑' n, shellWeight M b n := by
    filter_upwards [h] with q hq using shell_sum hb _ (fun i => by rw [Complex.norm_real]; exact hq i)
  have hT := tight_sum (fun _ => True) (fun q => reduce (a q))
    (fun q i => shellIndex (a q) M i / 2) (fun q i => (F q i:ℂ)) (fun z => (f z:ℂ)) hi
    (fun z _ => (Complex.continuous_ofReal.tendsto _).comp (hp z)) (fun _ h => (h trivial).elim)
    hB (fun n => ⟨box 0 ((8*n+10)*(M+1)),fun _ _ => trivial,
      Eventually.of_forall (fun _ _ _ hn => shell_cap M hn.le)⟩)
  have hlim := (Complex.continuous_re.tendsto _).comp hT.2
  simpa only [Function.comp_def,← Complex.ofReal_sum,← Complex.ofReal_tsum,Complex.ofReal_re]
    using hlim

end
end ConformalPhi4.Volume
