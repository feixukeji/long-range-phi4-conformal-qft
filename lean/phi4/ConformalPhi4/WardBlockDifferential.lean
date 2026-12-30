import ConformalPhi4.WardBlockLine

/-! Differentiate the normalized finite-torus expression before either
limit. The denominator derivative is subtracted at the same period. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {y : Blk} {X : Finset Blk} {n l r : ℕ} {f : Test}

open MobileSource
variable [NeZero P.L]

lemma affine_log {x y : ℝ} {p : ℝ → ℝ} (hx : x ≠ 0) (hp : ∀ t, p t = x + t*y) :
    HasDerivAt (fun t => Real.log (p t)) (y / x) 0 := by
  have h : HasDerivAt p y 0 := by
    rw [funext hp]
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x)
  have h₀ : p 0 = x := by rw [hp,zero_mul,add_zero]
  simpa only [h₀] using h.log (by rwa [h₀])

omit [NeZero P.L] in
lemma route_affine {q : ℕ} {X Y : Sm → ℂ} {x y : ℂ} {p : ℝ → Sm → ℂ}
    (hx : Route A q l X x) (hy : Route A q l Y y)
    (hp : ∀ t, ∀ φ ∈ periodicSet (sideAt P.L q l), p t φ = X φ + (t:ℂ) * Y φ)
    (Z : ℂ) (t : ℝ) :
    (Volume.run A q l (p t) / Z).re =
      (Volume.run A q l X / Z).re + t * (Volume.run A q l Y / Z).re := by
  have ht := ((hx.add (hy.mul t)).congr (G := p t) (fun φ hφ => (hp t φ hφ).symm)).value
  rw [ht,hx.value,hy.value,add_div,Complex.add_re,mul_div_assoc,Complex.re_ofReal_mul]

def sourceLine (A : D.Dynamics P ε) (g m : ℝ) (k i l : ℕ) (v : RootChange A g m k) (f : Test)
    (h : CompactPath (Initial.offset A (k+i) f)) (q : ℕ) (t : ℝ) :=
  (after A g m (k+i) l h (f ∘ euclid) (evolvedLine A g m k i v t) q).re

def vacuumLine (A : D.Dynamics P ε) (g m : ℝ) (k i l : ℕ) (v : RootChange A g m k)
    (q : ℕ) (t : ℝ) :=
  let a := sideAt P.L q l
  (Volume.run A q l (evolvedLine A g m k i v t a) /
    Volume.run A q l (density₀ a A g m (k+i))).re

def logLine (A : D.Dynamics P ε) (g m : ℝ) (k i l : ℕ) (v : RootChange A g m k) (f : Test)
    (h : CompactPath (Initial.offset A (k+i) f)) (q : ℕ) (t : ℝ) :=
  Real.log (sourceLine A g m k i l v f h q t) - Real.log (vacuumLine A g m k i l v q t)

variable (d : WardCase F U ν) (hf : HasCompactSupport f)

include d in
lemma WardCase.vacuum_log (k i l : ℕ) (v : RootChange A g m k) :
    ∀ᶠ q in atTop, HasDerivAt (fun t => Real.log (vacuumLine A g m k i l v q t))
      (vacuumTerm A g m (k+i) l (periodicFree A g m k v i) q) 0 := by
  obtain ⟨room,rt,he,_⟩ := d.ready
  have ht : Tendsto (fun q => sideAt P.L q l) atTop atTop := tendsto_atTop_mono
    (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos q l)) tendsto_id
  obtain ⟨_,_,h₁⟩ := eval_one room rt he F.critical (k+i) l (d.periodic_shift k i v).fits
    (Volume.located_zero _)
  filter_upwards [ht.eventually (d.evolved_eq k i v),h₁,eventually_ge_atTop 26] with q hq hw hlarge
  have hv := route₀ F.critical (by omega : 29 ≤ q+3) room.triple he (k+i) l
  have hn : Volume.run A q l (density₀ (sideAt P.L q l) A g m (k+i)) ≠ 0 := by
    rw [hv.value]
    exact vacAll_ne rt F.critical (by omega) _ _
  have hh := route_affine hv hw (p := fun t => evolvedLine A g m k i v t (sideAt P.L q l))
    (fun t φ hφ => hq φ hφ t) (Volume.run A q l (density₀ (sideAt P.L q l) A g m (k+i)))
  rw [show vacuumTerm A g m (k+i) l (periodicFree A g m k v i) q =
    vacuumTerm A g m (k+i) l (periodicFree A g m k v i) q / 1 by rw [div_one]]
  apply affine_log one_ne_zero
  intro t
  specialize hh t
  rw [div_self hn,Complex.one_re] at hh
  exact hh

include d hf in
lemma WardCase.sourced_log {x : R3} (hr : Encloses (Initial.boxAt x r) f)
    (k i l : ℕ) (v : RootChange A g m k) (h : CompactPath (Initial.offset A (k+i) f))
    (hd : den A g m (k+i) l r x f ≠ 0) :
    ∀ᶠ q in atTop, HasDerivAt (fun t => Real.log (sourceLine A g m k i l v f h q t))
      (sourcedTerm A g m (k+i) l f h (periodicFree A g m k v i) q) 0 := by
  obtain ⟨room,rt,he,_⟩ := d.ready
  have ht : Tendsto (fun q => sideAt P.L q l) atTop atTop := tendsto_atTop_mono
    (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos q l)) tendsto_id
  have hX := Initial.boxAt_poly P.odd.pos x r
  have hH := offset_confined hr A (k+i)
  have hJ := Initial.Encloses.located (B := Initial.boxAt x r) (f := f) hr hf
  obtain ⟨_,_,h₁⟩ := eval_dressed room rt he F.critical (k+i) l hX hH hJ (d.periodic_shift k i v)
  have hu := (unit_before room.toRoom F.critical (k+i) hX).shift hH hX.2
  obtain ⟨_,_,h₂⟩ := eval_one room rt he F.critical (k+i) l hu hJ
  have hden := (Complex.continuous_re.tendsto _).comp
    (after_single room rt he F.critical (k+i) l hX hH hJ)
  let z := Real.exp (quadratic (f ∘ euclid) (band A l) / 2)
  have hz : Complex.exp ((quadratic (f ∘ euclid) (band A l):ℂ)/2) = (z:ℂ) := by
    simp [z,Complex.ofReal_exp]
  have heq : (terminal A g m (k+i+l) (Volume.propagate A g m (k+i) (f ∘ euclid)
      (unitData A g m (k+i) (Initial.boxAt x r) (Initial.offset A (k+i) f)) l)).re =
      den A g m (k+i) l r x f := by rw [den,price_eq]; rfl
  rw [hz,Complex.re_ofReal_mul,heq] at hden
  filter_upwards [ht.eventually (d.evolved_eq k i v),h₁,h₂,
    hden.eventually_ne (mul_ne_zero (Real.exp_pos _).ne' hd)] with q hq hw hb hn
  let a := sideAt P.L q l
  let j := f ∘ euclid
  have hb' := hb.congr (G := dressed h j a (density₀ a A g m (k+i)))
    (fun φ _ => (split_single A g m (k+i) hH φ j).symm)
  apply affine_log hn
  intro t
  refine route_affine hb' hw (p := fun t => dressed h j a (evolvedLine A g m k i v t a))
    ?_ _ t
  intro t φ hφ
  have hp : φ + wrap a h ∈ periodicSet a :=
    fun x z => congrArg₂ (· + ·) (hφ x z) (wrap_periodic h x z)
  refine (congrArg (Complex.exp (FluctuationLaw.smearSource j φ : ℂ) * ·) (hq _ hp t)).trans ?_
  simp only [wrappedOne,dressed,mul_add,j,a]
  ring

def rootLog (A : D.Dynamics P ε) (g m : ℝ) (hf : HasCompactSupport f)
    (k i l : ℕ) (v : RootChange A g m k) (z : Volume.Grid) (q : ℕ) :=
  let x := displacement P i z
  let b := chooseBox f hf
  let h : Encloses (Initial.boxAt (-x) b.r) (Initial.recenter f hf x) :=
    (Initial.recenter_test b.bounded x).encloses b.radius
  logLine A g m k i l v (Initial.recenter f hf x) (offset_confined h A (k+i)).compact q

include d in
lemma WardCase.root_log (k i l : ℕ) (v : RootChange A g m k) (z : Volume.Grid) :
    ∀ᶠ q in atTop, HasDerivAt (rootLog A g m hf k i l v z q)
      (periodicRoot A g m hf k i l v z q) 0 := by
  let x := displacement P i z
  let b := chooseBox f hf
  let u := Initial.recenter f hf x
  have h : Encloses (Initial.boxAt (-x) b.r) u := (Initial.recenter_test b.bounded x).encloses b.radius
  have hd : den A g m (k+i) l b.r (-x) u ≠ 0 := by
    have hv := d.floor b.bounded b.radius (k+i) l x
    change 1 ≤ _ * |den A g m (k+i) l b.r (-x) u| at hv
    intro he; rw [he,abs_zero,mul_zero] at hv; linarith
  filter_upwards [d.sourced_log (recenter_compact hf x) h k i l v (offset_confined h A (k+i)).compact hd,
    d.vacuum_log k i l v] with q hs hv
  exact hs.sub hv

theorem WardCase.root_log_limit (k i l : ℕ) (v : RootChange A g m k) (z : Volume.Grid) :
    Tendsto (fun q => deriv (rootLog A g m hf k i l v z q) 0) atTop
      (𝓝 (d.rootForm hf k i l z v.mark)) := by
  refine (d.periodic_limit hf k i l v z).congr' ?_
  filter_upwards [d.root_log hf k i l v z] with q h using h.deriv.symm

end
end ConformalPhi4.Limit
