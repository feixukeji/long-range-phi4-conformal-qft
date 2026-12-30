import ConformalPhi4.Point.EndProbe

/-! 取探针的比值并估计线性泛函的范数和一次列的读数。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS Dynamics FSp
open Dynamics.Frame EndPoint
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B R M : ℝ} {A : D.Dynamics P ε} {f : Test} {n r : ℕ}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P} {ν : Law}
  {y : Blk} {z : E3} {x : R3}

def probeNorm (D : DCutoff) (P : Plan N) (R M : ℝ) (r : ℕ) :=
  endCost D P M r * fillPrice P (EndPoint.blocks r) * floorPrice D R M

lemma probeNorm_pos (D : DCutoff) (P : Plan N) (R : ℝ) (hM : 0 ≤ M) (r : ℕ) :
    0 < probeNorm D P R M r :=
  mul_pos (mul_pos (endCost_pos _ _ hM _) (fill_pos ..)) (Real.exp_pos _)

def readHere (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (x : R3) (f : Test) (u : Data A) :=
  endRead A g m n f (EndPoint.contact A g m n (Initial.boxAt x r) u)

def denHere (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (x : R3) (f : Test) :=
  endRead A g m n f (EndPoint.unitMark A g m n (Initial.boxAt x r))

lemma local_eq (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (x : R3) (f : Test) (u : Data A) :
    localReading A g m n r x f u =
      (readHere A g m n r x f u).re / (denHere A g m n r x f).re := rfl

variable (d : WardCase F U ν) (hf : Initial.TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
    (hy : y ∈ Initial.boxAt x r)
    (hd : 1 ≤ floorPrice D R M * |(denHere A g m n r x f).re|)

include d hf hr hy in
lemma read_here_bound (n : ℕ) (v : A.V y) :
    let X := Initial.boxAt x r
    Summable (endTerm A g m n f (EndPoint.contact A g m n X v.val)) ∧
    ‖readHere A g m n r x f v.val‖ ≤
      endCost D P M r * (fillPrice P (EndPoint.blocks r) * A.combined v) := by
  have hX := Initial.boxAt_poly P.odd.pos x r
  have h := (contact_budget (F := F) hX hy v n).end_read d.ctx hf hr n
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (fill_box P x r) (combined_nn _)) (endCost_pos _ _ hf.2.1 _).le)⟩

include d hf hr hy in
lemma local_affine (n : ℕ) (v w : A.V y) (a : ℝ) :
    localReading A g m n r x f (a • v.val + w.val) =
      a * localReading A g m n r x f v.val + localReading A g m n r x f w.val := by
  let X := Initial.boxAt x r
  let S := fun u : A.V y => endTerm A g m n f (EndPoint.contact A g m n X u.val)
  have h (u) : Summable (S u) := (read_here_bound d hf hr hy n u).1
  have he : readHere A g m n r x f (a • v.val + w.val) =
      (a:ℂ)*readHere A g m n r x f v.val + readHere A g m n r x f w.val := by
    rw [readHere,contact_affine,endRead]
    change _ = (a:ℂ) * ∑' Y, S v Y + ∑' Y, S w Y
    rw [← tsum_mul_left,← ((h v).mul_left (a:ℂ)).tsum_add (h w)]
    refine tsum_congr fun Y => ?_
    simp only [S,X,endTerm,Initial.translate,Pi.add_apply,Pi.smul_apply,Complex.real_smul,
      add_mul,mul_assoc]
  rw [local_eq,local_eq,local_eq,he,Complex.add_re,Complex.re_ofReal_mul,add_div,mul_div_assoc]

include d hf hr hy hd in
lemma local_bound (v : A.V y) :
    |localReading A g m n r x f v.val| ≤ probeNorm D P R M r * A.combined v := by
  let Z := (denHere A g m n r x f).re
  have hp : 0 < |Z| := pos_of_mul_pos_right (zero_lt_one.trans_le hd)
    (show 0 ≤ floorPrice D R M from (Real.exp_pos _).le)
  rw [local_eq,abs_div,div_le_iff₀ hp]
  refine (Complex.abs_re_le_norm _).trans ((read_here_bound d hf hr hy n v).2.trans ?_)
  refine (le_mul_of_one_le_right (mul_nonneg (endCost_pos D P hf.2.1 r).le
    (mul_nonneg (fill_pos ..).le (combined_nn v))) hd).trans_eq ?_
  unfold probeNorm; ring

include d hf hr hy hd in
lemma local_lead (s : LinearSite A g m n y z) :
    let h := (Initial.offset A n f:E3 → ℝ) z
    |localReading A g m n r x f s.mark.val - h| ≤
      probeNorm D P R M r * attachRate P * (readPrice P .linear + |h|) * ε^(1/2:ℝ) := by
  intro h
  let Z := (denHere A g m n r x f).re
  have hp : 0 < |Z| := pos_of_mul_pos_right (zero_lt_one.trans_le hd)
    (show 0 ≤ floorPrice D R M from (Real.exp_pos _).le)
  have ht := site_read d.ctx hf hr hy s
  have h₁ := (Complex.abs_re_le_norm _).trans ht
  rw [Complex.sub_re,Complex.re_ofReal_mul] at h₁
  rw [local_eq,div_sub' (abs_pos.mp hp),mul_comm Z h,abs_div,div_le_iff₀ hp]
  refine (le_mul_of_one_le_right (abs_nonneg _) hd).trans ?_
  refine (mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hd)).trans_eq ?_
  change endCost D P M r * (attachRate P * fillPrice P (EndPoint.blocks r)) *
    (readPrice P .linear + |h|) * ε^(1/2:ℝ) * (floorPrice D R M * |Z|) = _
  unfold probeNorm Z; ring

end
end ConformalPhi4.Limit
