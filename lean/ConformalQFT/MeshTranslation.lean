import ConformalQFT.MeshPeriod
import ConformalQFT.MeshNormal
import ConformalQFT.SpinTemper
import ConformalPhi4.UV.Normalize

/-! Translation on the odd cube with antiperiodic boundary conditions.
The induced signed permutation preserves both the precision form and
Lebesgue measure. The signed extension is stationary even at finite N. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4
open private discrete_translate from ConformalQFT.MeshPeriod
noncomputable section
set_option maxHeartbeats 1300000

abbrev Coordinates (N : ℕ) := Box N → ℝ
def action (s g m : ℝ) (N : ℕ) (x : Coordinates N) :=
  -quadratic (operator N s) x - ∑ i, potential s g m (x i)

def twistedLaw (s g m : ℝ) (N : ℕ) : Measure (Coordinates N) :=
  MeasureTheory.volume.tilted (action s g m N)

variable {N : ℕ}

def residue (hN : Odd N) (z : Site) : Box N :=
  ⟨z - N • blockIndex N z,by
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ((mem_sites_iff_index hN (blockIndex N z) z).mpr rfl)
    rw [eq_sub_of_add_eq' he] at hx
    exact hx⟩

def sign (N : ℕ) (z : Site) := (-1:ℝ)^(blockIndex N z 1)

def extend (hN : Odd N) (x : Coordinates N) : Spin :=
  fun z => sign N z * x (residue hN z)

def signedLaw (s g m : ℝ) (hN : Odd N) : State :=
  (twistedLaw s g m N).map (extend hN)

def paddedLaw (s g m : ℝ) (N : ℕ) : State :=
  (twistedLaw s g m N).map (replace (cube (N/2)) 0)

lemma action_continuous (s g m : ℝ) (N : ℕ) : Continuous (action s g m N) := by
  unfold action quadratic potential wick4 wick2
  fun_prop

lemma extend_continuous (hN : Odd N) : Continuous (extend hN) :=
  continuous_pi fun _ => continuous_const.mul (continuous_apply _)

lemma residue_add (hN : Odd N) (z : Site) :
    (residue hN z).val + N • blockIndex N z = z := sub_add_cancel _ _

lemma index_eq (hN : Odd N) (x : Box N) (w : Site) :
    blockIndex N (x.val + N • w) = w :=
  (mem_sites_iff_index hN w _).mp (Finset.mem_image.mpr ⟨x.val,x.property,add_comm _ _⟩)

lemma index_add (hN : Odd N) (z w : Site) :
    blockIndex N (z + N • w) = blockIndex N z + w := by
  have he := index_eq hN (residue hN z) (blockIndex N z + w)
  rwa [smul_add,← add_assoc,residue_add] at he

lemma residue_shift (hN : Odd N) (z w : Site) :
    residue hN (z + N • w) = residue hN z := by
  apply Subtype.ext
  change z + N • w - N • blockIndex N (z + N • w) = z - N • blockIndex N z
  rw [index_add hN,smul_add,add_sub_add_right_eq_sub]

lemma residue_self (hN : Odd N) (x : Box N) : residue hN x.val = x := by
  have he : blockIndex N x.val = 0 := by simpa using index_eq hN x 0
  exact Subtype.ext (by simp [residue,he])

lemma extend_self (hN : Odd N) (x : Coordinates N) (i : Box N) :
    extend hN x i.val = x i := by
  have he : blockIndex N i.val = 0 := by simpa using index_eq hN i 0
  simp [extend,sign,he,residue_self]

lemma extend_shift (hN : Odd N) (x : Coordinates N) (z w : Site) :
    extend hN x (z + N • w) = (-1:ℝ)^(w 1) * extend hN x z := by
  rw [extend,extend,residue_shift,sign,index_add hN,Pi.add_apply,zpow_add₀ (by norm_num),
    sign,mul_comm _ ((-1:ℝ)^(w 1)),mul_assoc]

def rotate (hN : Odd N) (a : Site) : Equiv.Perm (Box N) where
  toFun i := residue hN (i.val + a)
  invFun i := residue hN (i.val - a)
  left_inv i := by
    have he := residue_shift hN ((residue hN (i.val+a)).val - a) (blockIndex N (i.val+a))
    rw [sub_add_eq_add_sub,residue_add,add_sub_cancel_right,residue_self] at he
    exact he.symm
  right_inv i := by
    have he := residue_shift hN ((residue hN (i.val-a)).val + a) (blockIndex N (i.val-a))
    rw [add_right_comm,residue_add,sub_add_cancel,residue_self] at he
    exact he.symm

def translate (hN : Odd N) (a : Site) (x : Coordinates N) : Coordinates N :=
  fun i => extend hN x (i.val + a)

lemma extend_translate (hN : Odd N) (a : Site) (x : Coordinates N) :
    extend hN (translate hN a x) = SpinTemper.shift a (extend hN x) := by
  funext z
  rw [extend,translate,sign,← extend_shift,add_right_comm,residue_add]
  rfl

lemma translate_volume (hN : Odd N) (a : Site) :
    MeasurePreserving (translate hN a) := by
  let e := rotate hN a
  have hp : MeasurePreserving (fun x : Coordinates N => fun i => x (e i)) := by
    have h := volume_measurePreserving_piCongrLeft (fun _ => ℝ) e.symm
    have he : (fun x : Coordinates N => fun i => x (e i)) =
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm : Coordinates N → Coordinates N) := by
      funext x i
      simpa only [Equiv.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e.symm x (e i)).symm
    rwa [he]
  have hs (i : Box N) : MeasurePreserving (fun r : ℝ => sign N (i.val+a) * r) := by
    unfold sign
    rw [neg_one_zpow_eq_ite]
    split
    · simp only [one_mul]
      exact MeasurePreserving.id _
    · simp only [neg_one_mul]
      exact Measure.measurePreserving_neg _
  exact (volume_preserving_pi (α' := fun _ => ℝ) (β' := fun _ => ℝ)
    (f := fun i r => sign N (i.val+a)*r) hs).comp hp

lemma operator_translate (hN : Odd N) (a : Site) (s : ℝ) (i j : Box N) :
    operator N s i j = sign N (i.val+a) * sign N (j.val+a) *
      operator N s (rotate hN a i) (rotate hN a j) := by
  have he := discrete_translate hN (fun p => (symbol p)^s)
    ((residue hN (i.val+a)).val - (residue hN (j.val+a)).val)
    (blockIndex N (i.val+a) - blockIndex N (j.val+a))
  rw [smul_sub,sub_add_sub_comm,residue_add,residue_add,add_sub_add_right_eq_sub,Pi.sub_apply,
    sub_eq_add_neg (blockIndex N (i.val+a) 1),zpow_add₀ (by norm_num),zpow_neg,
    ← inv_zpow,inv_neg,inv_one] at he
  exact he

lemma sign_sq (N : ℕ) (z : Site) : sign N z ^ 2 = 1 := by
  rw [sign,neg_one_zpow_eq_ite]
  split <;> norm_num

lemma action_translate (hN : Odd N) (s g m : ℝ) (a : Site) (x : Coordinates N) :
    action s g m N (translate hN a x) = action s g m N x := by
  have hq : quadratic (operator N s) (translate hN a x) = quadratic (operator N s) x := by
    unfold quadratic
    refine congrArg (· / 2) (Fintype.sum_equiv (rotate hN a) _ _ fun i =>
      Fintype.sum_equiv (rotate hN a) _ _ fun j => ?_)
    change sign N (i.val+a)*x (rotate hN a i) * operator N s i j *
      (sign N (j.val+a)*x (rotate hN a j)) = _
    rw [operator_translate hN a s i j]
    simp only [sign,neg_one_zpow_eq_ite]
    split_ifs <;> ring
  rw [action,action,hq]
  refine congrArg (_ - ·) (Fintype.sum_equiv (rotate hN a) _ _ fun i => ?_)
  change potential s g m (sign N (i.val+a)*x (rotate hN a i)) = _
  rw [sign,neg_one_zpow_eq_ite]
  split <;> unfold potential wick4 wick2 <;> ring

theorem translate_law (hN : Odd N) (s g m : ℝ) (a : Site) :
    (twistedLaw s g m N).map (translate hN a) = twistedLaw s g m N := by
  have h := translate_volume hN a
  have he := Flow.FC.UV.tilted_push MeasureTheory.volume h.measurable
    (action_continuous s g m N).measurable
  rw [h.map_eq,show action s g m N ∘ translate hN a = action s g m N from
    funext (action_translate hN s g m a)] at he
  exact he.symm

theorem signed_stationary (hN : Odd N) (s g m : ℝ) (a : Site) :
    (signedLaw s g m hN).map (SpinTemper.shift a) = signedLaw s g m hN := by
  have hm := (extend_continuous hN).measurable
  have ha : Measurable (SpinTemper.shift a) := measurable_pi_lambda _ fun _ =>
    measurable_pi_apply _
  rw [signedLaw,Measure.map_map ha hm,show SpinTemper.shift a ∘ extend hN =
    extend hN ∘ translate hN a from funext fun x => (extend_translate hN a x).symm,
    ← Measure.map_map hm (translate_volume hN a).measurable,translate_law]

end
end ConformalQFT.Lattice.Mesh
