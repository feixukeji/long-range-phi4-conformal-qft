import ConformalQFT.WightmanRotation

/-! Continued rotation orbits on words. Their width depends on the
distance of the compact supports to the time-zero hyperplane. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1200000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}

lemma rotation_inside (u : Direction) (w : Word) :
    ∀ᶠ t : ℝ in 𝓝 0, supported timePlane.side (carry (rotation u t) w.val) := by
  have he (f : Test) (hf : f ∈ w.val) :
      ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ tsupport f, rotation u t x ∈ timePlane.side := by
    apply (show IsCompact (tsupport f) from (w.property f hf).1).eventually_forall_of_forall_eventually
    intro x hx
    have ho : IsOpen timePlane.side := isOpen_lt continuous_const
      (show Continuous (fun y : R3 => ⟪timePlane.normal,y⟫_ℝ) by fun_prop)
    exact ((rotation_curve u).1.tendsto (0,x)).eventually (ho.mem_nhds (by
      simpa using (w.property f hf).2 hx))
  have h := (w.val.finite_toSet.eventually_all).mpr he
  exact h.mono fun t ht => carry_inside w.property ht

def rotated (V : Word → H) (u : Direction) (w : Word) (t : ℝ) :=
  vec V (carry (rotation u t) w.val)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
@[simp] lemma rotated_zero (V : Word → H) (u : Direction) (w : Word) :
    rotated V u w 0 = V w := by simp [rotated]

omit [CompleteSpace H] in
lemma rotate_inner (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V)
    (u : Direction) (w v : Word) {a b c d : ℝ} (he : a+b = c+d)
    (ha : supported timePlane.side (carry (rotation u a) w.val))
    (hb : supported timePlane.side (carry (rotation u b) v.val))
    (hc : supported timePlane.side (carry (rotation u c) w.val))
    (hd : supported timePlane.side (carry (rotation u d) v.val)) :
    ⟪rotated V u w a,rotated V u v b⟫_ℂ = ⟪rotated V u w c,rotated V u v d⟫_ℂ := by
  let w' : Word := ⟨_,hc⟩
  let v' : Word := ⟨_,hb⟩
  let A := rotation u (a-c)
  have hw : carry A w'.val = carry (rotation u a) w.val := by
    simp only [A,w',carry_comp,rotation_add,sub_add_cancel]
  have hv' : carry (dual A) v'.val = carry (rotation u d) v.val := by
    simp only [A,v',rotation_dual,carry_comp,rotation_add,show a-c+b = d by linarith]
  have h := moved_inner hi hv A w' v' (hw.symm ▸ ha) (hv'.symm ▸ hd)
  rw [hw,hv'] at h
  unfold rotated
  rw [vec_eq hb,vec_eq hc]
  exact h

lemma rotation_extend (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (u : Direction) (w : Word) :
    ∃ f : ℂ → H, strip f ∧ ∀ᶠ t : ℝ in 𝓝 0, f t = rotated V u w t := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (rotation_inside u w)
  have h' (x : ℝ) (hx : x ∈ Icc (-2*(r/4)) (2*(r/4))) :
      supported timePlane.side (carry (rotation u x) w.val) := by
    apply h
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  have ha : SymmetricCurve (rotated V u w) (r/4) :=
    ⟨fun t ht => vec_limit hi hc hv (rotation_curve u) t w (h' _ ht)
      nhdsWithin_le_nhds (eventually_mem_nhdsWithin.mono h'),
      fun _ h₁ _ h₂ _ h₃ _ h₄ he => rotate_inner hi hv u w w he
        (h' _ h₁) (h' _ h₂) (h' _ h₃) (h' _ h₄)⟩
  have hp : 0 < r/4 := by positivity
  obtain ⟨f,hf,he⟩ := strip_extension hp ha
  exact ⟨f,⟨_,hp,hf⟩, (eventually_mem_set.mpr (Ioo_mem_nhds (neg_lt_zero.mpr hp) hp)).mono he⟩

def later (w : Word) : Word :=
  ⟨_,shift_side (show 0 ≤ e₀ 0 by simp) w.property⟩

lemma rotation_later (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V)
    (u : Direction) (w : Word) :
    ∀ᶠ t : ℝ in 𝓝 0, rotated V u (later w) t =
      transOp V (Real.cos t • e₀) (transOp V (Real.sin t • u.val) (rotated V u w t)) := by
  filter_upwards [rotation_inside u w,(Real.continuous_cos.tendsto 0).eventually
    (lt_mem_nhds (by simp : 0 < Real.cos 0))] with t ht hcos
  have h1 : 0 ≤ (Real.cos t • e₀) 0 := by simpa using hcos.le
  have h2 : 0 ≤ (Real.sin t • u.val) 0 := by simp
  have he := DFunLike.congr_fun (trans_add hi hv h1 h2) (rotated V u w t)
  refine Eq.trans ?_ he
  unfold rotated later
  rw [trans_vec hi hv (show 0 ≤ (Real.cos t • e₀ + Real.sin t • u.val) 0 from add_nonneg h1 h2)
    ht,carry_comp,carry_comp,rotation_shift]

end
end ConformalQFT.Spacetime.Wick
