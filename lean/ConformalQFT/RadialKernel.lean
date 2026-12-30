import ConformalQFT.RadialDefinitions
import ConformalQFT.EuclideanCovariance

/-! The radial Gram form at different radii. When the inside list
shrinks, only its own nearest-neighbor factors can grow. -/
open MeasureTheory Set Filter Topology Finset
namespace ConformalQFT.Radial
open ConformalPhi4 Flow.FC
noncomputable section
set_option maxHeartbeats 1400000

variable {ν : Law} {S : Moments} {Δ r : ℝ}

def joined (x y : Tuple) (r : ℝ) : Fin (x.n+y.n) → R3 :=
  Fin.append (J ∘ x.x) (fun i => r • y.x i)

lemma exterior (x : Tuple) (i : Fin x.n) : 1 < ‖J (x.x i)‖ := by
  rw [norm_J,one_lt_inv₀ (x.inside i).1]
  exact (x.inside i).2

lemma joined_conf (x y : Tuple) (hr : r ∈ Ioc (0:ℝ) 1) :
    joined x y r ∈ Conf _ _ := by
  have hne (i : Fin x.n) (j : Fin y.n) : J (x.x i) ≠ r • y.x j := fun h => by
    have h₁ := exterior x i
    rw [h] at h₁
    exact (shrink y r hr).inside j |>.2.not_ge h₁.le
  intro i j h
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [joined,Fin.append_left,Fin.append_right,Function.comp_apply] at h
  · exact congrArg _ (x.distinct (J_injective h))
  · exact (hne _ _ h).elim
  · exact (hne _ _ h.symm).elim
  · exact congrArg _ (y.distinct (smul_right_injective R3 hr.1.ne' h))

def normalization (Δ : ℝ) (x : Tuple) := ∏ i, ‖x.x i‖^(-2*Δ)
def scaled (S : Moments) (Δ : ℝ) (x y : Tuple) (r : ℝ) :=
  r^(Δ*y.n) * (normalization Δ x * S (x.n+y.n) (joined x y r))

lemma scaled_eq (S : Moments) (Δ : ℝ) (x y : Tuple) (hr : r ∈ Ioc (0:ℝ) 1) :
    scaled S Δ x y r = r^(Δ*y.n) * kernel Δ S x (shrink y r hr) := rfl

lemma scaled_continuous (hs : HasPointwiseCorrelations ν S) (Δ : ℝ) (x y : Tuple) :
    ContinuousOn (scaled S Δ x y) (Ioc 0 1) := by
  have hj : Continuous (joined x y) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.addCases <;> simp only [joined,Fin.append_left,Fin.append_right] <;> fun_prop
  exact (continuousOn_id.rpow_const (fun r hr => Or.inl hr.1.ne')).mul
    (continuousOn_const.mul ((hs.cont _).comp hj.continuousOn fun _ hr => joined_conf _ _ hr))

lemma scaled_symmetric (hi : IsScaleInvariantField Δ ν) (hs : HasPointwiseCorrelations ν S)
    (x y : Tuple) (hr : r ∈ Ioc (0:ℝ) 1) :
    r^(Δ*x.n) * kernel Δ S (shrink x r hr) y = scaled S Δ x y r := by
  have he : (Fin.append (J ∘ fun i => r • x.x i) y.x) =
      fun i => r⁻¹ • joined x y r i := by
    funext i
    cases i using Fin.addCases <;> simp only [joined,Fin.append_left,Fin.append_right,
      Function.comp_apply,J_smul,inv_smul_smul₀ hr.1.ne']
  change r^(Δ*x.n) * ((∏ i, ‖r • x.x i‖^(-2*Δ)) *
    S (x.n+y.n) (Fin.append (J ∘ fun i => r • x.x i) y.x)) = _
  simp only [norm_smul_of_nonneg hr.1.le,Real.mul_rpow hr.1.le (norm_nonneg _),
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [he,Euclidean.scale hi hs _ _ (inv_pos.mpr hr.1) _ (joined_conf x y hr),
    Real.inv_rpow hr.1.le,← Real.rpow_neg hr.1.le,neg_neg,← Real.rpow_mul_natCast hr.1.le]
  have hp : r^(Δ*y.n) =
      r^(Δ*x.n) * r^(-2*Δ*x.n) * r^((↑(x.n+y.n):ℝ)*Δ) := by
    rw [← Real.rpow_add hr.1,← Real.rpow_add hr.1]
    congr 1
    push_cast
    ring
  rw [scaled,normalization,hp]
  ring

private lemma separation (x y : Tuple) :
    ∃ c > (0:ℝ), (∀ i, 1+c ≤ ‖J (x.x i)‖) ∧
      (∀ i j, i ≠ j → c ≤ ‖J (x.x i) - J (x.x j)‖) ∧
      (∀ i j, i ≠ j → c ≤ ‖y.x i - y.x j‖) := by
  have ha : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i, 1+c ≤ ‖J (x.x i)‖ := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun c : ℝ => 1+c) (𝓝[>] 0) (𝓝 1) := by
      simpa using! (continuous_const.add continuous_id : Continuous fun c : ℝ => 1+c).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    exact ht.eventually_le_const (exterior x i)
  have aux {m : ℕ} (f : Fin m → R3) (hf : Function.Injective f) :
      ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → c ≤ ‖f i - f j‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    exact (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne h))))).mono fun _ h _ => h
  exact (eventually_mem_nhdsWithin.and
    (ha.and ((aux (J ∘ x.x) (J_injective.comp x.distinct)).and (aux _ y.distinct)))).exists

lemma scaled_bounded (hd : 0 < Δ) (hb : NearestNeighborBound Δ S)
    (h₀ : ∀ x, S 0 x = 1) (h₁ : ∀ x, S 1 x = 0) (x y : Tuple) :
    ∃ B ≥ (0:ℝ), ∀ r ∈ Ioc (0:ℝ) 1, |scaled S Δ x y r| ≤ B := by
  have hsmall : ∀ m : ℕ, m < 2 → ∀ z, |S m z| ≤ 1 := by
    intro m hm z
    interval_cases m <;> simp [h₀,h₁]
  by_cases hn : 2 ≤ x.n+y.n
  swap
  · refine ⟨|normalization Δ x|,abs_nonneg _,fun r hr => ?_⟩
    rw [scaled,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
    exact (mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one hr.1.le hr.2 (by positivity))).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hsmall _ (by omega) _))
  obtain ⟨C,hC,h⟩ := hb _ hn
  obtain ⟨c,hc,hx,h₁,h₂⟩ := separation x y
  refine ⟨|normalization Δ x| * (C * ((c^(-Δ))^x.n * (c^(-Δ))^y.n)),by positivity,?_⟩
  intro r hr
  let z := joined x y r
  have hn' := hr.1
  have cross (i j) : c ≤ ‖J (x.x i) - r • y.x j‖ := by
    have h' : ‖r • y.x j‖ < 1 := ((shrink y r hr).inside j).2
    exact le_trans (by linarith [hx i]) (norm_sub_norm_le _ _)
  have hleft (i) : c ≤ neighborDistance hn z (Fin.castAdd y.n i) := by
    refine Finset.le_inf' _ _ fun j hj => ?_
    have hj' := (mem_erase.mp hj).1
    cases j using Fin.addCases with
    | left j =>
      simp only [z,joined,Fin.append_left,Function.comp_apply]
      exact h₁ _ _ fun he => hj' (congrArg _ he.symm)
    | right j =>
      simp only [z,joined,Fin.append_left,Fin.append_right,Function.comp_apply]
      exact cross i j
  have hright (i) : r*c ≤ neighborDistance hn z (Fin.natAdd x.n i) := by
    refine Finset.le_inf' _ _ fun j hj => ?_
    have hj' := (mem_erase.mp hj).1
    cases j using Fin.addCases with
    | left j =>
      simp only [z,joined,Fin.append_left,Fin.append_right,Function.comp_apply]
      rw [norm_sub_rev]
      exact (mul_le_of_le_one_left hc.le hr.2).trans (cross j i)
    | right j =>
      simp only [z,joined,Fin.append_right]
      rw [← smul_sub,norm_smul_of_nonneg hr.1.le]
      exact mul_le_mul_of_nonneg_left (h₂ _ _ fun he => hj' (congrArg _ he.symm)) hr.1.le
  have hp := h z (joined_conf x y hr)
  rw [Fin.prod_univ_add] at hp
  have pl := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => Real.rpow_nonneg (hc.le.trans (hleft i)) (-Δ))
    (fun i _ => Real.rpow_le_rpow_of_nonpos hc (hleft i) (neg_nonpos.mpr hd.le))
  have pr := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => Real.rpow_nonneg ((mul_pos hr.1 hc).le.trans (hright i)) (-Δ))
    (fun i _ => Real.rpow_le_rpow_of_nonpos (mul_pos hr.1 hc) (hright i) (neg_nonpos.mpr hd.le))
  simp only [prod_const,card_univ,Fintype.card_fin] at pl pr
  rw [scaled,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul pl pr
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg
        ((mul_pos hr.1 hc).le.trans (hright i)) _) (by positivity)) hC.le))
      (abs_nonneg _)) (Real.rpow_pos_of_pos hr.1 _).le).trans_eq ?_
  rw [Real.mul_rpow hr.1.le hc.le,mul_pow,← Real.rpow_mul_natCast hr.1.le (-Δ),
    neg_mul,Real.rpow_neg hr.1.le]
  have hne := (Real.rpow_pos_of_pos hr.1 (Δ*y.n)).ne'
  field_simp

end
end ConformalQFT.Radial
