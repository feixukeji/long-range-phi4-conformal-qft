import ConformalQFT.WightmanDelayLimit

/-! Exchanging the first two points of the second word. At the tied
height this is exactly a permutation of the joined configuration. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1100000
variable {n m : ℕ}

def exchange (n : ℕ) : Equiv.Perm (Fin (n+2)) := Equiv.swap 0 1
@[simp] lemma exchange_zero (n : ℕ) : exchange n 0 = 1 := Equiv.swap_apply_left _ _
@[simp] lemma exchange_one (n : ℕ) : exchange n 1 = 0 := Equiv.swap_apply_right _ _
@[simp] lemma exchange_twice (i : Fin (n+2)) : exchange n (exchange n i) = i :=
  Equiv.swap_apply_self _ _ _

lemma lag_exchange (i : Fin (n+2)) : lag (exchange n i) = lag i := by
  by_cases h : i = 0
  · simp [h,lag]
  by_cases h' : i = 1
  · simp [h',lag]
  rw [exchange,Equiv.swap_apply_of_ne_of_ne h h']

lemma exchange_preserves (n : ℕ) :
    MeasurePreserving (fun x : Sites (n+2) => x ∘ exchange n) volume volume := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => R3) (exchange n)
  have h : (fun x : Sites (n+2) => x ∘ exchange n) = e := by
    funext x i
    obtain ⟨j,rfl⟩ := (exchange n).surjective i
    simp only [Function.comp_apply,exchange_twice,e,MeasurableEquiv.piCongrLeft_apply_apply]
  rw [h]
  exact volume_measurePreserving_piCongrLeft _ _

lemma tensor_exchange (f : Tests (n+2)) (x : Sites (n+2)) :
    tensor (f ∘ exchange n) (x ∘ exchange n) = tensor f x := by
  rw [tensor_apply,tensor_apply]
  exact Equiv.prod_comp (exchange n) (fun i => (f i (x i) : ℂ))

lemma ofFn_exchange (f g : Test) (u : Tests n) :
    List.ofFn ((Fin.cons f (Fin.cons g u) : Tests (n+2)) ∘ exchange n) =
      g::f::List.ofFn u := by
  have h (i : Fin n) : exchange n i.succ.succ = i.succ.succ := by
    apply Equiv.swap_apply_of_ne_of_ne
    · exact Fin.succ_ne_zero _
    · exact fun he => Fin.succ_ne_zero _ (Fin.succ_injective _ he)
  simp only [List.ofFn_succ,Function.comp_apply,Fin.succ_zero_eq_one,
    exchange_zero,exchange_one,h,Fin.cons_zero,Fin.cons_succ]
  rfl

def rightPerm (m n : ℕ) : Equiv.Perm (Fin (m+(n+2))) :=
  let f : Fin (m+(n+2)) → Fin (m+(n+2)) :=
    Fin.append (fun i => i.castAdd (n+2)) (fun i => (exchange n i).natAdd m)
  Function.Involutive.toPerm f (by
    intro i
    cases i using Fin.addCases <;> simp [f])

lemma joined_exchange (a : Points m) (s : ℝ) (x : Sites (n+2)) :
    joined a (stagger s 0 x) ∘ rightPerm m n = joined a (stagger s 0 (x ∘ exchange n)) := by
  funext i
  change joined _ _ (Fin.append (fun j => j.castAdd (n+2))
    (fun j => (exchange n j).natAdd m) i) = _
  cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,joined,stagger_zero,
    Pi.add_apply,realSites,Function.comp_apply,delay,lag_exchange]

lemma spacelike_symm {x y : R3} (h : 0 < interval (x-y)) : 0 < interval (y-x) := by
  rw [← neg_sub,interval]
  simp only [PiLp.neg_apply,neg_sq]
  exact h

lemma exchange_cont (n : ℕ) :
    Continuous (fun x : Sites (n+2) => x ∘ exchange n) := continuous_pi fun i =>
  continuous_apply (exchange n i)

end
end ConformalQFT.Spacetime.Wick
