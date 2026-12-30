import ConformalQFT.WightmanTransport

/-! Integrating the local product law on the path model of the universal
cover. In a family of nearby paths the ratio of the two lifts is local
at every parameter. Applying this to a homotopy with moving endpoint
also proves the multiplication rule for pointwise products of paths. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Transport
noncomputable section
set_option maxHeartbeats 1000000
variable {K : Type} [Group K] {L : Motion → K}

def travel (h : LocalLaw L) (p : Lift) : Time → K :=
  (exists_solution h (continuous_pos_path p)).choose

@[simp] lemma travel_zero (h : LocalLaw L) (p : Lift) : travel h p 0 = 1 :=
  (exists_solution h (continuous_pos_path p)).choose_spec.1

lemma travel_rule (h : LocalLaw L) (p : Lift) : Follows L (pos p) (travel h p) :=
  (exists_solution h (continuous_pos_path p)).choose_spec.2

def integrate (h : LocalLaw L) (p : Lift) : K := travel h p 1

private lemma close_paths (h : LocalLaw L) {U : Set Motion} (hU : U ∈ 𝓝 1)
    (hl : ∀ A ∈ U, ∀ B ∈ U, L (A*B) = L A * L B) (p q : Lift)
    (he : ∀ t, pos q t / pos p t ∈ U) :
    integrate h q = L (pos q 1 / pos p 1) * integrate h p := by
  let F (t : Time) := L (pos q t / pos p t) * travel h p t
  have hf : Follows L (pos q) F := by
    intro t
    filter_upwards [travel_rule h p t,(nearby (continuous_pos_path p) t).eventually hU,
      (nearby (continuous_pos_path q) t).eventually hU] with s hs hp hq
    unfold F
    rw [hs,← mul_assoc,← hl _ (he s) _ hp,div_mul_div_cancel,
      ← mul_assoc,← hl _ hq _ (he t),div_mul_div_cancel]
  have hu := unique (travel_rule h q) hf (by simp [F,h.one])
  exact congrFun hu 1

lemma family {X : Type} [TopologicalSpace X] (h : LocalLaw L) (p : X → Lift)
    (hc : Continuous (fun z : X × Time => pos (p z.1) z.2)) (x : X) :
    ∀ᶠ y in 𝓝 x, integrate h (p y) = L (pos (p y) 1 / pos (p x) 1) * integrate h (p x) := by
  obtain ⟨U,hU,hl⟩ := rectangle h
  have he : ∀ᶠ y in 𝓝 x, ∀ t ∈ (univ : Set Time), pos (p y) t / pos (p x) t ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have h' : Continuous (fun z : X × Time => pos (p z.1) z.2 / pos (p x) z.2) :=
      hc.div' ((continuous_pos_path (p x)).comp continuous_snd)
    exact (h'.tendsto (x,t)).eventually (by simpa using (show ∀ᶠ A in 𝓝 (1 : Motion), A ∈ U from hU))
  exact he.mono fun y hy => close_paths h hU hl _ _ (fun t => hy t trivial)

lemma homotopy (h : LocalLaw L) {p q : Lift} (he : equivalent p q) :
    integrate h p = integrate h q := by
  obtain ⟨F,hF,hends,hbase⟩ := he
  let b (r t : Time) : Motion := ⟨F (r,t),hF _⟩
  let a (r : Time) := pathOf (b r) ((F.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _) (Subtype.ext (hbase r).1)
  have ha : Continuous (fun z : Time × Time => pos (a z.1) z.2) :=
    F.continuous.subtype_mk hF
  have ha' : IsLocallyConstant (fun r => integrate h (a r)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro r
    filter_upwards [family h a ha r] with s hs
    have heq : pos (a s) 1 = pos (a r) 1 :=
      Subtype.ext ((hbase s).2.trans (hbase r).2.symm)
    rw [hs,heq,div_self',h.one,one_mul]
  have h0 : a 0 = p := lift_ext fun t => Subtype.ext (hends t).1
  have h1 : a 1 = q := lift_ext fun t => Subtype.ext (hends t).2
  simpa only [h0,h1] using ha'.apply_eq_of_preconnectedSpace 0 1

lemma product (h : LocalLaw L) (p q r : Lift) (hr : ∀ t, r.val t = p.val t * q.val t) :
    integrate h r = integrate h p * integrate h q := by
  let b (s t : Time) := pos p (s*t) * pos q t
  have hb : Continuous (Function.uncurry b) := by
    exact ((continuous_pos_path p).comp (continuous_fst.mul continuous_snd)).mul
      ((continuous_pos_path q).comp continuous_snd)
  let a (s : Time) := pathOf (b s) (hb.comp (continuous_const.prodMk continuous_id))
    (by simp [b])
  have h0 : a 0 = q := lift_ext fun t => by simp [a,b]
  have h1 : a 1 = r := lift_ext fun t => by
    simp only [a,pos_pathOf,b,one_mul]
    exact Subtype.ext (hr t).symm
  have he (s : Time) : pos (a s) 1 = pos p s * pos q 1 := by
    change pos p (s*1) * pos q 1 = _
    rw [mul_one]
  have ha : Follows L (pos p) (fun s => integrate h (a s)) := by
    intro s
    filter_upwards [family h a hb s] with u hu
    simpa only [he,mul_div_mul_right_eq_div] using hu
  have hc : Follows L (pos p) (fun s => travel h p s * integrate h q) := by
    intro s
    filter_upwards [travel_rule h p s] with u hu
    rw [hu,mul_assoc]
  have h' := congrFun (unique ha hc (by simp [h0])) 1
  rw [h1] at h'
  exact h'

lemma local_eq (h : LocalLaw L) :
    ∀ᶠ p in 𝓝 (pathOf (fun _ => 1) continuous_const rfl), integrate h p = L (pos p 1) := by
  let e := pathOf (fun _ => 1) continuous_const rfl
  have he : integrate h e = 1 := by
    have H : Follows L (pos e) (fun _ => 1) := fun _ =>
      Eventually.of_forall fun _ => by simp [e,h.one]
    exact congrFun (unique (travel_rule h e) H (travel_zero h e)) 1
  filter_upwards [family h id continuous_pos e] with p hp
  change integrate h p = L (pos p 1 / pos e 1) * integrate h e at hp
  rw [he,mul_one,show pos e 1 = 1 from rfl,div_one] at hp
  exact hp

section Unitary
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : Motion → H ≃ₗᵢ[ℂ] H}

lemma orbit (h : LocalLaw A) (p : Lift) (v : Time → H)
    (hv : ∀ t, ∀ᶠ s in 𝓝 t, v s = A (pos p s / pos p t) (v t)) :
    integrate h p (v 0) = v 1 := by
  have hc : IsLocallyConstant (fun t => travel h p t (v 0) = v t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    filter_upwards [travel_rule h p t,hv t] with s hs hs'
    rw [hs,hs']
    exact propext (A _).injective.eq_iff
  have he : travel h p 0 (v 0) = v 0 := by simp
  exact (hc.apply_eq_of_preconnectedSpace 1 0).mpr he

theorem unitary (h : LocalLaw A) (hc : ∀ v, ContinuousAt (fun a => A a v) 1)
    {Ω : H} (ho : ∀ᶠ a in 𝓝 (1 : Motion), A a Ω = Ω) :
    UnitaryAction (integrate h) Ω := by
  refine ⟨fun _ _ => homotopy h,fun p q r hr => product h p q r hr, ?_,?_⟩
  · intro v
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have ht : Tendsto (fun q => pos q 1 / pos p 1) (𝓝 p) (𝓝 1) := by
      simpa using ((continuous_pos_time 1).tendsto p).div_const (pos p 1)
    have hv := (hc (integrate h p v)).tendsto.comp ht
    rw [h.one,LinearIsometryEquiv.coe_one,id_eq] at hv
    exact hv.congr' ((family h id continuous_pos p).mono fun q hq =>
      (congrArg (fun u : H ≃ₗᵢ[ℂ] H => u v) hq).symm)
  · exact fun p => orbit h p (fun _ => Ω) fun t =>
      ((nearby (continuous_pos_path p) t).eventually ho).mono fun _ hh => hh.symm

end Unitary
end
end ConformalQFT.Spacetime.Transport
