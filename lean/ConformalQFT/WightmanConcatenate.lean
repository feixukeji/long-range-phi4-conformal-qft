import ConformalQFT.WightmanPair

/-! Concatenation of words in a matrix element. The reverse of the
left tuple and the right tuple share a single ordered height schedule. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1200000
variable {n m : ℕ}

def splice {X : Type} (f : Fin n → X) (g : Fin m → X) : Fin (n+m) → X :=
  Fin.append (f ∘ Fin.rev) g

lemma ofFn_reverse {X : Type} (f : Fin n → X) :
    List.ofFn (f ∘ Fin.rev) = (List.ofFn f).reverse := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.ofFn_succ (f := f),List.reverse_cons,List.concat_eq_append]
    simp only [Function.comp_apply,Fin.rev_last,Fin.rev_castSucc]
    rw [← ih]
    rfl

lemma ofFn_splice {X : Type} (f : Fin n → X) (g : Fin m → X) :
    List.ofFn (splice f g) = (List.ofFn f).reverse ++ List.ofFn g := by
  rw [splice,List.ofFn_fin_append,ofFn_reverse]

lemma splice_preserves (n m : ℕ) :
    MeasurePreserving (fun a : Sites n × Sites m => splice a.1 a.2)
      (volume.prod volume) volume := by
  let e := (finSumFinEquiv (m := n) (n := m)).trans (turnPerm n m)
  let u := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => R3)).symm
  let v := MeasurableEquiv.piCongrLeft (fun _ => R3) e
  have hu : MeasurePreserving u volume volume := volume_measurePreserving_sumPiEquivProdPi_symm _
  have hv : MeasurePreserving v volume volume := volume_measurePreserving_piCongrLeft _ e
  have he : (fun a : Sites n × Sites m => splice a.1 a.2) = v ∘ u := by
    funext a j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Function.comp_apply,show v = MeasurableEquiv.piCongrLeft (fun _ => R3) e from rfl,
      MeasurableEquiv.piCongrLeft_apply_apply]
    cases i with
    | inl i =>
      change splice a.1 a.2 (turn n m (i.castAdd m)) = a.1 i
      simp [turn,splice]
    | inr i =>
      change splice a.1 a.2 (turn n m (i.natAdd n)) = a.2 i
      simp [turn,splice]
  rw [he]
  exact hv.comp hu

lemma splice_tensor (f : Tests n) (g : Tests m) (x : Sites n) (y : Sites m) :
    tensor (splice f g) (splice x y) = conj (tensor f x) * tensor g y := by
  simp only [tensor_apply,splice,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    Function.comp_apply,map_prod,Complex.conj_ofReal]
  exact congrArg (· * ∏ i, (g i (y i) : ℂ))
    (Equiv.prod_comp Fin.revPerm (fun i => (f i (x i) : ℂ)))

lemma ticks_left (i : Fin n) (m : ℕ) : ticks (i.castAdd m) = (n:ℝ) - ticks i.rev := by
  have h : (i.rev.val:ℝ)+1+i.val = n := by
    exact_mod_cast (show i.rev.val+1+i.val = n by simp only [Fin.val_rev]; omega)
  unfold ticks
  rw [Fin.val_castAdd]
  linarith

lemma ticks_right (n : ℕ) (i : Fin m) : ticks (i.natAdd n) = (n:ℝ)+ticks i := by
  simp [ticks,add_assoc]

lemma joined_plane (r : ℝ) (x : Sites n) (y : Sites m) :
    joined (plane (height r) x) (plane (height r) y) =
      offset (timeStep (-(n:ℝ)*r)) (plane (height r) (splice x y)) := by
  simp only [plane_height]
  funext i j
  cases i using Fin.addCases with
  | left i =>
    rw [joined,Fin.append_left,offset,ticks_left,splice,Fin.append_left]
    fin_cases j <;> simp [mirror,above,timeStep,wick]
    ring
  | right i =>
    rw [joined,Fin.append_right,offset,ticks_right,splice,Fin.append_right]
    fin_cases j <;> simp [above,timeStep,wick]
    ring

end
end ConformalQFT.Spacetime.Wick
