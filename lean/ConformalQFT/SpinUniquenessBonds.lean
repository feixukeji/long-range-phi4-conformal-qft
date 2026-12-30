import ConformalQFT.SpinUniquenessTwist
import ConformalQFT.SpinUniquenessFusion

/-! A bond carries one independent color. Its first end lies at an
ordinary vertex, the second may be an external source. The three possible
markings implement the energy difference, a cross product, and a skew
product of the two replicas. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1300000

abbrev Bond (V : Type) := V × Option V
abbrev Field (V : Type) := V → Plane
variable {V Y : Type}

def component (u : Field V) (z : Option V) (d : Bit) :=
  match z with
  | none => 1
  | some v => u v d

def endAt (e : Bond V) (i : Bit) := if i = 0 then some e.1 else e.2

def factor (e : Bond V) (b d : Bit) (u : Field V) :=
  ∑ t, sign (d * t) * (u e.1 t * component u e.2 (t + b))

lemma factor_eq (e : Bond V) (b d : Bit) (u : Field V) :
    factor e b d u = u e.1 0 * component u e.2 b +
      sign d * (u e.1 1 * component u e.2 (1+b)) := by
  have he : (Finset.univ : Finset Bit) = {0,1} := by decide
  simp [factor,he]

lemma factor_cont (e : Bond V) (b d : Bit) : Continuous (factor e b d) := by
  rcases e with ⟨i,_|j⟩ <;> unfold factor <;> simp only [component] <;> fun_prop

def spin (u : Field V) (i : V) (d : Bit) := split (u i) d

lemma spin_prod (u : Field V) (v w : V) (d d' : Bit) :
    spin u v d * spin u w d' =
      ((u v 0 + sign d * u v 1) * (u w 0 + sign d' * u w 1)) / 2 := by
  rw [spin, spin, split_apply,split_apply,div_mul_div_comm,← sq,Real.sq_sqrt (by norm_num)]

lemma ordinary (u : Field V) (v w : V) : factor (v,some w) 0 0 u =
    spin u v 0 * spin u w 0 + spin u v 1 * spin u w 1 := by
  simp [factor_eq,component,spin_prod]
  ring

lemma difference (u : Field V) (v w : V) : factor (v,some w) 1 0 u =
    spin u v 0 * spin u w 0 - spin u v 1 * spin u w 1 := by
  simp [factor_eq,component,spin_prod,bit_twice]
  ring

lemma exchange (u : Field V) (v w : V) : factor (v,some w) 0 1 u =
    spin u v 0 * spin u w 1 + spin u v 1 * spin u w 0 := by
  simp [factor_eq,component,spin_prod]
  ring

lemma source (u : Field V) (v : V) :
    factor (v,none) 0 0 u = Real.sqrt 2 * spin u v 0 := by
  simp only [factor_eq,component,spin,split_apply,sign_zero,one_mul,mul_one]
  field_simp

variable [Fintype Y]

def endMap (e : Y → Bond V) (p : Y × Bit) := endAt (e p.1) p.2
abbrev Ends (e : Y → Bond V) (v : V) := {p : Y × Bit // endMap e p = some v}

def coloring (e : Y → Bond V) : (Y → Bit) →+ Label (Ends e) where
  toFun r _ p := r p.val.1
  map_zero' := rfl
  map_add' _ _ := rfl

def twist (e : Y → Bond V) (b : Y → Bit) : Label (Ends e) :=
  fun _ p => p.val.2 * b p.val.1

def parity (d : Y → Bit) : (Y → Bit) →+ Bit where
  toFun r := ∑ i, d i * r i
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]

def weight [Fintype V] (a : V → ℝ) (g : ℝ) (u : Field V) :=
  ∏ v, density (a v) g (u v)

variable [Fintype V] [DecidableEq V]

lemma group_ends (u : Field V) (e : Y → Bond V) (r b : Y → Bit) :
    (∏ y, u (e y).1 (r y) * component u (e y).2 (r y + b y)) =
      ∏ v, ∏ p : Ends e v, u v ((coloring e r + twist e b) v p) := by
  let f (p : Y × Bit) := component u (endMap e p) (r p.1 + p.2 * b p.1)
  have he : (∏ p, f p) = (∏ y, u (e y).1 (r y) * component u (e y).2 (r y + b y)) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [show (Finset.univ : Finset Bit) = {0,1} by decide]
    simp [f,endMap,endAt,component]
  rw [← he, ← Fintype.prod_fiberwise (endMap e) f,Fintype.prod_option]
  have hn : (∏ p : {p // endMap e p = none}, f p.val) = 1 :=
    Finset.prod_eq_one fun p _ => by simp [f,p.property,component]
  rw [hn,one_mul]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun p _ => ?_
  unfold f
  rw [p.property]
  rfl

variable [DecidableEq Y]

lemma expand_factor (u : Field V) (e : Y → Bond V) (b d : Y → Bit) :
    (∏ y, factor (e y) (b y) (d y) u) =
      ∑ r, sign (parity d r) * ∏ v, ∏ p : Ends e v, u v ((coloring e r + twist e b) v p) := by
  unfold factor
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_mul_distrib, group_ends,← sign_sum]
  rfl

lemma fixed_integral (a : V → ℝ) {g : ℝ} (hg : 0 < g)
    (e : Y → Bond V) (b d : Y → Bit) :
    Integrable (fun u => weight a g u * ∏ y, factor (e y) (b y) (d y) u) ∧
    (∫ u, weight a g u * ∏ y, factor (e y) (b y) (d y) u) =
      twisted a g (coloring e) (twist e b) (parity d) := by
  let F (r : Y → Bit) (v : V) (t : Plane) :=
    density (a v) g t * ∏ p : Ends e v, t ((coloring e r + twist e b) v p)
  let G (r : Y → Bit) (u : Field V) := sign (parity d r) * ∏ v, F r v (u v)
  have hi (r : Y → Bit) : Integrable (G r) := by
    unfold G
    rw [volume_pi]
    exact (Integrable.fintype_prod (f := F r) fun v => port_int _ hg _).const_mul _
  have he (u : Field V) :
      weight a g u * (∏ y, factor (e y) (b y) (d y) u) = ∑ r, G r u := by
    rw [expand_factor,Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold weight G F
    rw [Finset.prod_mul_distrib,mul_left_comm]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun r _ => hi r),?_⟩
  rw [integral_finsetSum _ fun r _ => hi r]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold G
  rw [integral_const_mul,integral_fintype_prod_volume_eq_prod (F r)]
  rfl

theorem fixed_graph (a : V → ℝ) {g : ℝ} (hg : 0 < g) (e : Y → Bond V) :
    ∃ (J : Type) (_ : Fintype J) (P : J → Wiring (Ends e)) (w : J → ℝ),
      (∀ j, valid (P j)) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ b d : Y → Bit, (∫ u, weight a g u * ∏ y, factor (e y) (b y) (d y) u) =
        ∑ j, w j * value (P j) (coloring e) (twist e b) (parity d) := by
  obtain ⟨J,hJ,P,w,hp,hw,h⟩ := finite_twist a hg (coloring e)
  exact ⟨J,hJ,P,w,hp,hw,fun b d => (fixed_integral a hg e b d).2.trans (h _ _)⟩

end
end ConformalQFT.Lattice.Uniqueness.Tangle
