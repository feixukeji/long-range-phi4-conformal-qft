import ConformalQFT.RadialGapInversion

/-! The two projections commute with radial time. The double difference
acts by four on its image. -/
namespace ConformalQFT.Radial
open MeasureTheory Filter Topology Set ConformalPhi4
open scoped InnerProductSpace ComplexConjugate
open Mark (Channel)
noncomputable section
set_option maxHeartbeats 1800000
variable {n m : ℕ} {u : Fin n → Test} {v : Fin m → Test}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Δ : ℝ} {ν : Law} {S : Moments} {V : Tuple → H} {D : ℝ → H →L[ℂ] H}
    {R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H} {F : H ≃ₗᵢ[ℂ] H}

def project (c : Channel) (Ω : H) (R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H) (v : H) :=
  match c with
  | .scalar => v - ⟪Ω,v⟫_ℂ • Ω
  | .spin j _ =>
    (v - R (mirror 0) v) - (R (mirror j) v - R (mirror 0) (R (mirror j) v))

lemma project_continuous (c : Channel) (Ω : H)
    (R : (R3 ≃ₗᵢ[ℝ] R3) → H ≃ₗᵢ[ℂ] H) : Continuous (project c Ω R) := by
  cases c <;> unfold project <;> dsimp only <;> fun_prop

def mult (c : Channel) : ℝ := match c with
  | .scalar => 1
  | .spin .. => 4

lemma mult_pos (c : Channel) : 0 < mult c := by cases c <;> norm_num [mult]

lemma mirror_comm (i j : Fin 3) (x : Tuple) :
    rotate (mirror i) (rotate (mirror j) x) = rotate (mirror j) (rotate (mirror i) x) := by
  have hh : mirror i * mirror j = mirror j * mirror i := by
    ext v l
    change (if l = i then -(if l = j then -v l else v l) else (if l = j then -v l else v l)) =
      (if l = j then -(if l = i then -v l else v l) else (if l = i then -v l else v l))
    split_ifs <;> rfl
  rw [← rotate_mul,hh,rotate_mul]

variable [CompleteSpace H]
namespace Realizes
variable (h : Realizes Δ S V D R F)
include h

lemma mirror_invol (i : Fin 3) (v : H) : R (mirror i) (R (mirror i) v) = v := by
  let T := (R (mirror i)).toContinuousLinearEquiv.toContinuousLinearMap
  have he : T.comp T = ContinuousLinearMap.id ℂ H := by
    refine ContinuousLinearMap.ext_on h.1 ?_
    rintro _ ⟨x,rfl⟩
    change R (mirror i) (R (mirror i) (V x)) = V x
    rw [h.2.2.2.1,h.2.2.2.1,mirror_twice]
  exact DFunLike.congr_fun he v

lemma mirrors (i j : Fin 3) (v : H) :
    R (mirror i) (R (mirror j) v) = R (mirror j) (R (mirror i) v) := by
  let T := fun i => (R (mirror i)).toContinuousLinearEquiv.toContinuousLinearMap
  have he : (T i).comp (T j) = (T j).comp (T i) := by
    refine ContinuousLinearMap.ext_on h.1 ?_
    rintro _ ⟨x,rfl⟩
    change R (mirror i) (R (mirror j) (V x)) = R (mirror j) (R (mirror i) (V x))
    rw [h.2.2.2.1,h.2.2.2.1,h.2.2.2.1,h.2.2.2.1,mirror_comm]
  exact DFunLike.congr_fun he v

lemma project_time (c : Channel) {t : ℝ} (ht : 0 ≤ t) (v : H) :
    D t (project c (V empty) R v) = project c (V empty) R (D t v) := by
  cases c with
  | scalar =>
    rw [project,project,map_sub,map_smul,h.on_empty _ ht,← ContinuousLinearMap.adjoint_inner_left,
      (h.adjoint _ ht).adjoint_eq,h.on_empty _ ht]
  | spin => simp only [project,map_sub,h.rotate_time _ t ht]

lemma omega [IsProbabilityMeasure ν] (hs : HasPointwiseCorrelations ν S) :
    ⟪V empty,V empty⟫_ℂ = 1 := by
  rw [h.2.1,kernel]
  have he : (∏ i, ‖empty.x i‖ ^ (-2*Δ)) = 1 := Finset.prod_eq_one fun i _ => Fin.elim0 i
  rw [he,one_mul]
  exact (congrArg Complex.ofReal (empty_value hs _)).trans Complex.ofReal_one

lemma project_pair [IsProbabilityMeasure ν] (hs : HasPointwiseCorrelations ν S)
    (c : Channel) (v w : H) :
    ⟪project c (V empty) R v, project c (V empty) R w⟫_ℂ =
      (mult c : ℂ) * ⟪v,project c (V empty) R w⟫_ℂ := by
  cases c with
  | scalar =>
    have he : ⟪V empty,project .scalar (V empty) R w⟫_ℂ = 0 := by
      rw [project,inner_sub_right,inner_smul_right,h.omega hs,mul_one,sub_self]
    rw [project,inner_sub_left,inner_smul_left,he,mul_zero,sub_zero,mult,Complex.ofReal_one,one_mul]
  | spin j hj =>
    let z := project (.spin j hj) (V empty) R w
    have ha : R (mirror 0) z = -z := by
      simp only [z,project,map_sub,h.mirror_invol]
      abel
    have hb : R (mirror j) z = -z := by
      simp only [z,project,map_sub,h.mirrors j 0,h.mirror_invol]
      abel
    have hx (i : Fin 3) (hi : R (mirror i) z = -z) (x : H) :
        ⟪R (mirror i) x,z⟫_ℂ = -⟪x,z⟫_ℂ := by
      rw [← (R (mirror i)).inner_map_map, h.mirror_invol,hi,inner_neg_right]
    change ⟪(v - R (mirror 0) v) -
      (R (mirror j) v - R (mirror 0) (R (mirror j) v)),z⟫_ℂ = ↑(4:ℝ) * ⟪v,z⟫_ℂ
    rw [inner_sub_left,inner_sub_left,inner_sub_left,hx 0 ha,hx 0 ha,hx j hb]
    push_cast
    ring

lemma fast_shift {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (v : H)
    (hb : ∀ β ∈ Ioo (0:ℝ) γ, ∃ C ≥ (0:ℝ), ∀ k : ℕ,
      ‖⟪v,D ((k+1:ℕ)*τ) v⟫_ℂ‖ ≤ C * Real.exp (-(k*τ)*β)) : v ∈ h.fast hγ := by
  have ht := (half_pos hτ).le
  refine h.fast_of_time hγ ht (h.sharpen hγ hτ fun β hβ => ?_)
  obtain ⟨C,hC,hb⟩ := hb β hβ
  refine ⟨C+1,by positivity,fun k => ?_⟩
  have hk : 0 ≤ (k:ℝ)*τ := by positivity
  rw [← ContinuousLinearMap.adjoint_inner_right,(h.adjoint _ ht).adjoint_eq,
    ← h.add_time _ hk _ ht,← h.add_time _ ht _ (add_nonneg hk ht),
    show τ/2 + (k*τ+τ/2) = (k+1:ℕ)*τ by push_cast; ring]
  exact (hb k).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.exp_pos _).le)

end Realizes
end
end ConformalQFT.Radial
