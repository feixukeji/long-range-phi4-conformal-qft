import ConformalQFT.RadialGapSourceSign

/-! A finite-volume identity at every periodic field, valid eventually in
the side length. A central representative is priced before the additional
`k` free steps. The equality at the output retains the complete mark. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {n l k : ℕ} {a b : ℝ}
    {f h : Cylinder}

lemma evolved_linear (F : Dynamics.Frame A g m C B) (n k : ℕ) (v w : A.RealV) (c : ℝ) :
    evolved F n (v+c • w) k = evolved F n v k + c • evolved F n w k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evolved,evolved,evolved,ih,map_add,map_smul]

lemma evolved_first (F : Dynamics.Frame A g m C B) (n k : ℕ) (v : A.RealV) :
    evolved F n v (k+1) = evolved F (n+1) (F.freeR n v) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evolved,ih,evolved,show n+(k+1) = n+1+k by omega]

lemma evolved_even (F : Dynamics.Frame A g m C B) (n k : ℕ) (v : A.RealV) :
    evolved F n (A.realEven v) k = A.realEven (evolved F n v k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evolved,ih,evolved,F.free_parity]

def Same (f h : Cylinder) :=
  ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ ∈ periodicSet a, f a φ = h a φ

lemma side_tends (P : Plan N) (l : ℕ) : Tendsto (fun q => sideAt P.L q l) atTop atTop :=
  tendsto_atTop_mono (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos _ _)) tendsto_id

variable [NeZero P.L]

def cylEquiv : Cylinder ≃ ({a : ℕ // NeZero a} → Sm → ℂ) where
  toFun f a := @f a.val a.property
  invFun f a h := f ⟨a,h⟩
  left_inv _ := rfl
  right_inv _ := rfl

scoped instance cylGroup : AddCommGroup Cylinder := cylEquiv.addCommGroup

scoped instance cylModule : Module ℝ Cylinder := cylEquiv.module ℝ

scoped instance (priority := high) cylSMul : SMul ℝ Cylinder := cylModule.toSMul

lemma sum_cylinder {ι : Type} (s : Finset ι) (u : ι → Cylinder) (c : ℕ) [NeZero c] (φ : Sm) :
    (∑ i ∈ s, u i) c φ = ∑ i ∈ s, u i c φ := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; rfl
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    rfl

def Pass (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ) (f h : Cylinder) :=
  ∀ᶠ q : ℕ in atTop, ∀ φ ∈ periodicSet ↑(q+3:ℕ),
    Route A q l (early A q l f φ) (emptyVac A g m q n l * h (q+3) φ)

def Carried (F : Dynamics.Frame A g m C B) (n l k : ℕ) (f : Cylinder) (a : ℝ) :=
  ∃ (v : A.RealV) (w : Sequence), Anchored.size v.val ≤ a ∧
    BeforeShift A {Δ₀} w (evolved F (n+l) v k).val.val ∧
    Pass A g m n (l+k) f (insertF A g m (n+(l+k)) w)

lemma Pass.congr {z : Cylinder} (hp : Pass A g m n l f z) (hs : Same f h) :
    Pass A g m n l h z := by
  filter_upwards [hp,(side_tends P l).eventually hs] with q hq he φ hφ
  refine (hq φ hφ).congr fun ψ hψ => he _ ?_
  exact fun x z => congrArg₂ (· + ·) (shrink_period A hφ l x z) (hψ x z)

lemma Pass.prepend {z : Cylinder} (hp : Pass A g m (n+1) l h z)
    (hs : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ ∈ periodicSet a,
      Integrable (shellEval A φ (f (a*P.L))) (lawAt A a) ∧
      integrate P.L (scalingDimension ε) (lawAt A a) (f (a*P.L)) φ =
        vacuum a A g m n * h a φ) :
    Pass A g m n (l+1) f z := by
  filter_upwards [hp,(side_tends P l).eventually hs] with q hq he φ hφ
  rw [emptyVac,mul_assoc]
  exact early_step A hφ (F := f (sideAt P.L q l * P.L)) (G := h (sideAt P.L q l))
    (hq φ hφ) (fun ψ hψ => (he ψ hψ).1) (fun ψ hψ => (he ψ hψ).2)

lemma Pass.initial (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (f : Cylinder) :
    Pass A g m n 0 f f := by
  filter_upwards with q φ _
  rw [Route,early,emptyVac,one_mul,shrink_zero,add_zero]
  rfl

lemma carry_single (d : Limit.PointCase F U ν) (n k : ℕ) (v : A.RealV) {w : Sequence}
    (hw : BeforeShift A {Δ₀} w v.val.val) :
    ∃ z : Sequence, BeforeShift A {Δ₀} z (evolved F n v k).val.val ∧
      Pass A g m n k (insertF A g m n w) (insertF A g m (n+k) z) := by
  induction k generalizing n v w with
  | zero => exact ⟨w,hw,Pass.initial ..⟩
  | succ k ih =>
    have hc := F.critical
    have hw' : BeforeShift A {Δ₀} (seqOne A g m n 0 w) (F.freeR n v).val.val := by
      have h := free_before d.ready.1 d.ready.2.2.1 F (F.step n) hw
      change BeforeShift _ _ _ ((F.step n).central v.val).val
      rw [Operators.central,LinearMap.comp_apply,move_val]
      exact h.root (by rw [parent_origin P]; exact mem_singleton_self _)
    obtain ⟨z,hz,hq⟩ := ih (n+1) (F.freeR n v) hw'
    rw [evolved_first,show n+(k+1) = n+1+k by omega]
    refine ⟨z,hz,hq.prepend ?_⟩
    obtain ⟨_,ht⟩ := hw.fits.next_bound
    filter_upwards [ht,eventually_ge_atTop 29] with a hu ha _ φ hp
    have hj := located_zero {Δ₀}
    have hs := hu.2.source P.odd hj
    have hx := hu.2 _ (mem_singleton_self _)
    refine ⟨int₁ ha hc n d.ready.1.triple d.ready.2.2.1 hp hu.1.controlled hj.1 hs hx,?_⟩
    have h := density₁_step ha hc n d.ready.1.triple d.ready.2.2.1 hp hu.1.controlled hj.1 hs hx
    rw [gain_zero,one_mul,next_zero] at h
    exact h

namespace Carried

lemma mono (hf : Carried F n l k f a) (h : a ≤ b) : Carried F n l k f b := by
  obtain ⟨v,w,hv,hw,hp⟩ := hf
  exact ⟨v,w,hv.trans h,hw,hp⟩

lemma congr (hf : Carried F n l k f a) (hs : Same f h) : Carried F n l k h a := by
  obtain ⟨v,w,hv,hw,hp⟩ := hf
  exact ⟨v,w,hv,hw,hp.congr hs⟩

lemma prepend (hh : Carried F (n+1) l k h a)
    (hs : ∀ᶠ c : ℕ in atTop, ∀ [NeZero c], ∀ φ ∈ periodicSet c,
      Integrable (shellEval A φ (f (c*P.L))) (lawAt A c) ∧
      integrate P.L (scalingDimension ε) (lawAt A c) (f (c*P.L)) φ =
        vacuum c A g m n * h c φ) :
    Carried F n (l+1) k f a := by
  obtain ⟨v,w,hv,hw,hp⟩ := hh
  refine ⟨v,w,hv,by rw [show n+(l+1) = n+1+l by omega]; exact hw,?_⟩
  rw [show n+(l+1+k) = n+1+(l+k) by omega,show l+1+k = l+k+1 by omega]
  exact hp.prepend hs

lemma zero (d : Limit.PointCase F U ν) (n l k : ℕ) : Carried F n l k 0 0 := by
  obtain ⟨w,hw⟩ := anchored_before d.ready.1 d.ready.2.2.1 F.critical (y := Δ₀) rfl (0 : A.V Δ₀)
  have hz : evolved F (n+l) 0 k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [evolved,ih,map_zero]
  refine ⟨0,blendSeq w w (-1),by simp,?_,?_⟩
  · rw [hz]
    simpa only [sub_self,Submodule.coe_zero] using hw.minus hw
  filter_upwards with q φ _
  rw [insertF,blendSeq,density_blend,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,
    add_neg_cancel,mul_zero]
  have h : Route A q (l+k) (fun _ => 0) 0 := by
    simpa using (Route.finset (A := A) (q := q) (k := l+k) (s := (∅ : Finset ℕ))
      (f := fun _ _ => 0) (z := fun _ => 0) (by simp))
  exact h

lemma blend (hf : Carried F n l k f a) (hh : Carried F n l k h b) (t : ℝ) :
    Carried F n l k (f + t • h) (a+|t| * b) := by
  obtain ⟨v,w,hv,hw,hp⟩ := hf
  obtain ⟨u,z,hu,hz,hq⟩ := hh
  refine ⟨v + t • u,blendSeq w z t,?_,?_,?_⟩
  · change Anchored.size (v.val + t • u.val) ≤ _
    refine (map_add_le_add _ _ _).trans (add_le_add hv ?_)
    rw [map_smul_eq_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  · rw [evolved_linear]
    exact hw.blend hz t
  filter_upwards [hp,hq] with q h₁ h₂ φ hφ
  rw [insertF,blendSeq,density_blend,mul_add,mul_left_comm _ (t:ℂ)]
  refine ((h₁ φ hφ).add ((h₂ φ hφ).mul t)).congr fun ψ _ => ?_
  change _ + (t:ℂ) * _ = _ + t • (_ : ℂ)
  rw [Complex.real_smul]
  rfl

lemma add (hf : Carried F n l k f a) (hh : Carried F n l k h b) :
    Carried F n l k (f+h) (a+b) := by simpa using hf.blend hh 1

lemma sub (hf : Carried F n l k f a) (hh : Carried F n l k h b) :
    Carried F n l k (f-h) (a+b) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_smul,sub_eq_add_neg] using hf.blend hh (-1)

lemma mul (d : Limit.PointCase F U ν) (hf : Carried F n l k f a) (t : ℝ) :
    Carried F n l k (t • f) (|t| * a) := by simpa using (zero d n l k).blend hf t

lemma sum (d : Limit.PointCase F U ν) {ι : Type} {s : Finset ι} {p : ι → ℝ} {u : ι → Cylinder}
    (h : ∀ i ∈ s, Carried F n l k (u i) (p i)) :
    Carried F n l k (∑ i ∈ s, u i) (∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero d _ _ _
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

end Carried
end
end ConformalQFT.Radial.Mark
