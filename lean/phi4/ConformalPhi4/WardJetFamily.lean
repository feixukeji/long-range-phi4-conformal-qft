import ConformalPhi4.WardAverageJet

/-! §3.1. Uniform control over the C² unit ball, without assuming bounded inclusions
of the direction unit ball into the Sobolev space. -/
open Filter Topology
namespace ConformalPhi4.BMS
noncomputable section

variable {E I J : Type} [NormedAddCommGroup E]

/-- Bounded and equicontinuous at every base point. -/
structure UniformValues (F : I → E → ℂ) : Prop where
  bd : ∀ x, ∃ b : ℝ, 0 ≤ b ∧ ∀ i, ‖F i x‖ ≤ b
  cont : ∀ x, ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ i, ‖F i y - F i x‖ ≤ ε

namespace UniformValues
variable {F G : I → E → ℂ}

theorem reindex (h : UniformValues F) (f : J → I) : UniformValues (fun j => F (f j)) where
  bd x := by obtain ⟨b,hb,hu⟩ := h.bd x; exact ⟨b,hb,fun _ => hu _⟩
  cont x ε he := (h.cont x ε he).mono fun _ hy _ => hy _

theorem add (hf : UniformValues F) (hg : UniformValues G) :
    UniformValues (fun i x => F i x + G i x) where
  bd x := by
    obtain ⟨a,ha,h⟩ := hf.bd x
    obtain ⟨b,hb,h'⟩ := hg.bd x
    exact ⟨a+b,by positivity,fun i => norm_add_le_of_le (h i) (h' i)⟩
  cont x ε he := by
    filter_upwards [hf.cont x _ (half_pos he),hg.cont x _ (half_pos he)] with y hy hz i
    rw [add_sub_add_comm]
    exact (norm_add_le_of_le (hy i) (hz i)).trans_eq (add_halves ε)

theorem mul (hf : UniformValues F) (hg : UniformValues G) :
    UniformValues (fun i x => F i x * G i x) where
  bd x := by
    obtain ⟨a,ha,h⟩ := hf.bd x
    obtain ⟨b,hb,h'⟩ := hg.bd x
    exact ⟨a*b,by positivity,fun i => (norm_mul _ _).trans_le (mul_le_mul (h i) (h' i)
      (norm_nonneg _) ha)⟩
  cont x ε he := by
    obtain ⟨a,ha,h⟩ := hf.bd x
    obtain ⟨b,hb,h'⟩ := hg.bd x
    let δ := ε/(a+b+1)
    have hd : 0 < δ := by unfold δ; positivity
    filter_upwards [hf.cont x _ hd,hg.cont x _ hd,hg.cont x 1 one_pos] with y hy hz hw i
    have hv : ‖G i y‖ ≤ b+1 := by
      exact (norm_le_norm_sub_add _ (G i x)).trans (by linarith [hw i,h' i])
    rw [show F i y * G i y - F i x * G i x =
      (F i y-F i x)*G i y + F i x*(G i y-G i x) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hy i) hv (norm_nonneg _) hd.le)
      (mul_le_mul (h i) (hz i) (norm_nonneg _) ha)).trans_eq ?_
    rw [show δ*(b+1)+a*δ = δ*(a+b+1) by ring]
    exact div_mul_cancel₀ ε (by positivity : a+b+1 ≠ 0)

end UniformValues

variable [NormedSpace ℝ E]

abbrev Dir (p : Seminorm ℝ E) := {v : E // p v ≤ 1}

def tested (p : Seminorm ℝ E) (j : ℕ) (F : I → E → ℂ)
    (u : I × (Fin j → Dir p)) (x : E) :=
  iteratedFDeriv ℝ j (F u.1) x (fun i => (u.2 i).val)

structure UniformJets (p : Seminorm ℝ E) (n : ℕ) (F : I → E → ℂ) : Prop where
  smooth : ∀ i, ContDiff ℝ n (F i)
  tests : ∀ j ≤ n, UniformValues (tested p j F)

def directional (p : Seminorm ℝ E) (F : I → E → ℂ) (u : I × Dir p) (x : E) :=
  fderiv ℝ (F u.1) x u.2.val

namespace UniformJets
variable {p : Seminorm ℝ E} {n : ℕ} {F G : I → E → ℂ}

theorem reindex (h : UniformJets p n F) (f : J → I) : UniformJets p n (fun j => F (f j)) :=
  ⟨fun _ => h.smooth _,fun j hj => (h.tests j hj).reindex (fun u : J × (Fin j → Dir p) => (f u.1,u.2))⟩

theorem lower (h : UniformJets p (n+1) F) : UniformJets p n F :=
  ⟨fun i => (h.smooth i).of_le (by exact_mod_cast Nat.le_succ n),
    fun j hj => h.tests j (Nat.le_succ_of_le hj)⟩

theorem values (h : UniformJets p n F) : UniformValues F := by
  have he := (h.tests 0 (Nat.zero_le n)).reindex (fun i : I => (i,Fin.elim0))
  simpa only [show tested p 0 F = (fun u => F u.1) from funext fun u => funext fun x => by simp [tested]] using he

lemma tested_succ (h : ∀ i, ContDiff ℝ (n+1 : ℕ) (F i)) {j : ℕ} (hj : j ≤ n)
    (u : I × (Fin (j+1) → Dir p)) :
    tested p (j+1) F u =
      tested p j (directional p F) ((u.1,u.2 (Fin.last j)),Fin.init u.2) := by
  funext x
  let v := (u.2 (Fin.last j)).val
  let A := ContinuousLinearMap.apply ℝ ℂ v
  have hd : ContDiff ℝ n (fderiv ℝ (F u.1)) := (h _).fderiv_right (by simp)
  change iteratedFDeriv ℝ (j+1) (F u.1) x (fun i => (u.2 i).val) =
    iteratedFDeriv ℝ j (A ∘ fderiv ℝ (F u.1)) x (fun i => ((Fin.init u.2) i).val)
  rw [iteratedFDeriv_succ_apply_right,A.iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast hj)]
  rfl

theorem diff (h : UniformJets p (n+1) F) : UniformJets p n (directional p F) := by
  refine ⟨fun u => ((h.smooth u.1).fderiv_right (by simp : (n:WithTop ℕ∞)+1 ≤ _)).clm_apply
    contDiff_const,fun j hj => ?_⟩
  have he := (h.tests (j+1) (Nat.succ_le_succ hj)).reindex
    (fun u : (I × Dir p) × (Fin j → Dir p) => (u.1.1,Fin.snoc u.2 u.1.2))
  simpa only [tested_succ h.smooth hj,Fin.snoc_last,Fin.init_snoc] using he

theorem succ (h : ∀ i, ContDiff ℝ (n+1 : ℕ) (F i)) (hv : UniformValues F)
    (hd : UniformJets p n (directional p F)) : UniformJets p (n+1) F := by
  refine ⟨h,fun j hj => ?_⟩
  cases j with
  | zero =>
    simpa only [show tested p 0 F = (fun u => F u.1) from funext fun u => funext fun x => by simp [tested]] using
      hv.reindex (Prod.fst : I × (Fin 0 → Dir p) → I)
  | succ j =>
    have hj' := Nat.le_of_succ_le_succ hj
    exact (show tested p (j+1) F = _ from funext (tested_succ h hj')).symm ▸
      (hd.tests j hj').reindex (fun u : I × (Fin (j+1) → Dir p) =>
        ((u.1,u.2 (Fin.last j)),Fin.init u.2))


theorem add (hf : UniformJets p n F) (hg : UniformJets p n G) :
    UniformJets p n (fun i x => F i x + G i x) := by
  refine ⟨fun i => (hf.smooth i).add (hg.smooth i),fun j hj => ?_⟩
  have e : tested p j (fun i x => F i x + G i x) =
      fun u x => tested p j F u x + tested p j G u x := by
    funext u x
    unfold tested
    rw [fun_iteratedFDeriv_add_apply ((hf.smooth u.1).of_le (by exact_mod_cast hj)).contDiffAt
      ((hg.smooth u.1).of_le (by exact_mod_cast hj)).contDiffAt]
    rfl
  rw [e]; exact (hf.tests j hj).add (hg.tests j hj)

theorem zero_order (h : UniformValues F) (hs : ∀ i, ContDiff ℝ (0:ℕ) (F i)) :
    UniformJets p 0 F := by
  refine ⟨hs,fun j hj => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hj
  rw [show tested p 0 F = (fun u => F u.1) by funext u x; simp [tested]]
  exact h.reindex _

theorem mul (hf : UniformJets p n F) (hg : UniformJets p n G) :
    UniformJets p n (fun i x => F i x * G i x) := by
  induction n generalizing I with
  | zero => exact zero_order (hf.values.mul hg.values) (fun i => (hf.smooth i).mul (hg.smooth i))
  | succ n ih =>
    refine succ (fun i => (hf.smooth i).mul (hg.smooth i)) (hf.values.mul hg.values) ?_
    let r : I × Dir p → I := Prod.fst
    have e : directional p (fun i x => F i x * G i x) =
        fun u x => F (r u) x * directional p G u x + G (r u) x * directional p F u x := by
      funext u x
      change fderiv ℝ (F u.1 * G u.1) x u.2.val = _
      rw [fderiv_mul ((hf.smooth _).differentiable (by simp) x)
        ((hg.smooth _).differentiable (by simp) x)]
      rfl
    rw [e]
    exact (ih (hf.lower.reindex r) hg.diff).add (ih (hg.lower.reindex r) hf.diff)

theorem singleton_exp {f : E → ℂ} (hf : UniformJets p n (fun _ : Unit => f)) :
    UniformJets p n (fun _ : Unit => fun x => Complex.exp (f x)) := by
  have hv : UniformValues (fun _ : Unit => fun x => Complex.exp (f x)) := by
    refine ⟨fun x => ⟨_,norm_nonneg _,fun _ => le_rfl⟩, fun x ε hε => ?_⟩
    have h := ((hf.smooth ()).continuous.cexp.tendsto x).eventually
      (Metric.ball_mem_nhds _ hε)
    exact h.mono fun y hy _ => by simpa [Metric.mem_ball,dist_eq_norm] using (Metric.mem_ball.mp hy).le
  induction n with
  | zero => exact zero_order hv (fun i => (hf.smooth i).cexp)
  | succ n ih =>
    refine succ (fun i => (hf.smooth i).cexp) hv ?_
    have e : directional p (fun _ : Unit => fun x => Complex.exp (f x)) =
        fun u x => Complex.exp (f x) * directional p (fun _ : Unit => f) u x := by
      funext u x
      unfold directional
      rw [((hf.smooth ()).differentiable (by simp) x).hasFDerivAt.cexp.fderiv]
      rfl
    rw [e]
    exact ((ih hf.lower).reindex (Prod.fst : Unit × Dir p → Unit)).mul hf.diff

end UniformJets
end
end ConformalPhi4.BMS
