import ConformalQFT.SpinUniquenessGraph

/-! A twist changes the color at a prescribed collection of half-edges.
For a fixed wiring, each possible twist has the same number of colorings.
A color character can change sign, but its absolute value after summation
cannot increase. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

variable {V X : Type} [AddCommGroup X] {I : V → Type} {P : Wiring I}

def closed (P : Wiring I) (c : X →+ Label I) (d : X →+ Bit) :=
  ∀ x, agrees P (c x) → d x = 0

def separates (P : Wiring I) (c : X →+ Label I) (b : Label I) (d : X →+ Bit) :=
  closed P c d ∧ ∃ x, agrees P (c x + b) ∧ d x = 1

def value (P : Wiring I) (c : X →+ Label I) (b : Label I) (d : X →+ Bit) : ℝ :=
  (if possible (agrees P) c b ∧ closed P c d then 1 else 0) -
    2 * (if separates P c b d then 1 else 0)

lemma agrees.zero (P : Wiring I) : agrees P 0 := fun _ _ _ _ => rfl

lemma value_origin (P : Wiring I) (c : X →+ Label I) (d : X →+ Bit) :
    value P c 0 d = if closed P c d then 1 else 0 := by
  have hp : possible (agrees P) c 0 := ⟨0,by rw [map_zero,add_zero]; exact agrees.zero _⟩
  have hn : ¬separates P c 0 d := by
    rintro ⟨h,x,hx,hd⟩
    rw [add_zero] at hx
    exact zero_ne_one ((h x hx).symm.trans hd)
  simp [value,hp,hn]

lemma value_trivial (P : Wiring I) (c : X →+ Label I) (b : Label I) :
    value P c b 0 = if possible (agrees P) c b then 1 else 0 := by
  have h : closed P c 0 := fun _ _ => rfl
  have hn : ¬separates P c b 0 := fun ⟨_,_,_,ht⟩ => zero_ne_one ht
  simp [value,h,hn]

lemma deficit (P : Wiring I) (c : X →+ Label I) (b : Label I) (d : X →+ Bit) :
    value P c b 0 * value P c 0 d - value P c b d =
      2 * (if separates P c b d then 1 else 0) := by
  rw [value_trivial,value_origin,value]
  by_cases ha : possible (agrees P) c b <;> by_cases hd : closed P c d <;>
    simp [ha,hd]

lemma value_add (P : Wiring I) (c : X →+ Label I) (b b' : Label I) :
    value P c b 0 * value P c b' 0 ≤ value P c (b+b') 0 := by
  simp only [value_trivial]
  by_cases hb : possible (agrees P) c b
  · by_cases hb' : possible (agrees P) c b'
    · have he : possible (agrees P) c (b+b') := by
        obtain ⟨x,hx⟩ := hb
        obtain ⟨y,hy⟩ := hb'
        exact ⟨x+y,by rw [map_add,add_add_add_comm]; exact hx.add hy⟩
      simp [hb,hb',he]
    · rw [if_neg hb',mul_zero]
      split <;> norm_num
  · rw [if_neg hb,zero_mul]
    split <;> norm_num

variable [Fintype X]

def trace (P : Wiring I) (c : X →+ Label I) (b : Label I) (d : X →+ Bit) :=
  ∑ x, if agrees P (c x + b) then sign (d x) else 0

lemma trace_shift (P : Wiring I) (c : X →+ Label I) (b : Label I) (d : X →+ Bit)
    (z : X) (hz : agrees P (c z + b)) :
    trace P c b d = trace P c 0 d * sign (d z) := by
  unfold trace
  rw [Finset.sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun x => ?_
  simp only [Equiv.coe_addRight,shift_iff (A := agrees P) (fun h h' => h.add h') c b hz]
  simp only [add_zero,map_add,sign_add,ite_mul,zero_mul]

lemma trace_origin (P : Wiring I) (c : X →+ Label I) (d : X →+ Bit) :
    trace P c 0 d = count (agrees P) c * (if closed P c d then 1 else 0) := by
  by_cases hd : closed P c d
  · rw [if_pos hd,mul_one]
    unfold trace count
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_zero]
    by_cases h : agrees P (c x)
    · rw [if_pos h,if_pos h,hd x h,sign_zero]
    rw [if_neg h,if_neg h]
  · rw [if_neg hd,mul_zero]
    unfold closed at hd
    push Not at hd
    obtain ⟨x,hx,hn⟩ := hd
    have ht := trace_shift P c 0 d x (by rwa [add_zero])
    rw [show sign (d x) = -1 from if_neg hn] at ht
    linarith

theorem trace_value (P : Wiring I) (c : X →+ Label I) (b : Label I) (d : X →+ Bit) :
    trace P c b d = count (agrees P) c * value P c b d := by
  by_cases hp : possible (agrees P) c b
  · obtain ⟨x,hx⟩ := hp
    rw [trace_shift P c b d x hx,trace_origin]
    have hp : possible (agrees P) c b := ⟨x,hx⟩
    by_cases h : closed P c d
    · rcases bit_cases (d x) with hd|hd
      · have hn : ¬separates P c b d := by
          rintro ⟨_,y,hy,hy'⟩
          have he := hx.add hy
          rw [add_add_add_comm,label_twice,add_zero,← map_add] at he
          have hf := h _ he
          rw [map_add,hd,hy',zero_add] at hf
          exact one_ne_zero hf
        simp [hd,value,hp,h,hn]
      · have ht : separates P c b d := ⟨h,x,hx,hd⟩
        rw [if_pos h,hd,sign_one,value,if_pos ⟨hp,h⟩,if_pos ht]
        ring
    · have hn : ¬separates P c b d := fun ht => h ht.1
      simp [h,value,hn]
  · have hn : ¬separates P c b d := fun ⟨_,x,hx,_⟩ => hp ⟨x,hx⟩
    rw [value,if_neg (fun h => hp h.1),if_neg hn,mul_zero,sub_zero,mul_zero]
    exact Finset.sum_eq_zero fun x _ => if_neg fun hx => hp ⟨x,hx⟩

variable [Fintype V] [∀ v, Fintype (I v)]

def twisted (a : V → ℝ) (g : ℝ) (c : X →+ Label I) (b : Label I) (d : X →+ Bit) :=
  ∑ x, sign (d x) * ∏ v, vertex (a v) g ((c x + b) v)

theorem finite_twist (a : V → ℝ) {g : ℝ} (hg : 0 < g) (c : X →+ Label I) :
    ∃ (J : Type) (_ : Fintype J) (P : J → Wiring I) (w : J → ℝ),
      (∀ j, valid (P j)) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ b d, twisted a g c b d = ∑ j, w j * value (P j) c b d := by
  obtain ⟨J,hJ,P,w,he,hw,hc⟩ := color_expansion I a hg
  refine ⟨J,hJ,P,fun j => w j * count (agrees (P j)) c,he,
    fun j => mul_nonneg (hw _) (Finset.sum_nonneg fun _ _ => by split <;> norm_num),fun b d => ?_⟩
  refine (hc X (fun x => c x + b) (fun x => sign (d x))).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_assoc,← trace_value]
  rfl

end
end ConformalQFT.Lattice.Uniqueness.Tangle
