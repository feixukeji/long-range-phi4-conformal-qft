import ConformalQFT.WightmanImaginary

/-! Independent imaginary translations, before and after the change of
coordinates. Their margins add, up to the fixed loss in the derivative
of the coordinate change. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1250000
variable {n : ℕ} {a b s t : ℝ} {z w : Points n} {A : Motion} {x : Sites n}

lemma imag_step (r : ℝ) : imag (timeStep r) = r • e₀ := by rw [timeStep,imag_wick]; simp

lemma scale_buffer (hz : z ∈ buffer n a) (ht : 0 < t) (he : ∀ i, imag (w i) = t • imag (z i)) :
    w ∈ buffer n (t*a) := by
  constructor
  · intro i
    have h := time_smul (x := imag (z i-timeStep a)) (hz.1 i) ht
    change timelike (imag _)
    rwa [imag_sub,he,imag_step,mul_smul,← smul_sub,← imag_step,← imag_sub]
  intro i j hij
  have h := time_smul (x := imag (z j-z i-timeStep (2*a))) (hz.2 i j hij) ht
  change timelike (imag _)
  rwa [imag_sub,imag_sub,he,he,imag_step,mul_left_comm,mul_smul,← smul_sub,← smul_sub,
    ← imag_step,← imag_sub,← imag_sub]

lemma add_buffer (hz : z ∈ buffer n a) (hw : w ∈ buffer n b) :
    z+w ∈ buffer n (a+b) := by
  constructor
  · intro i
    rw [Pi.add_apply,timeStep_add,add_sub_add_comm]
    exact upper_add (hz.1 i) (upper_sub (hw.1 i))
  intro i j hij
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,mul_add,timeStep_add,add_sub_add_comm]
  exact upper_add (hz.2 i j hij) (upper_sub (hw.2 i j hij))

lemma real_buffer (hz : z ∈ buffer n a) (x : Sites n) : realSites x+z ∈ buffer n a := by
  have he (i) : imag ((realSites x + z) i) = (1:ℝ) • imag (z i) := by
    simp [realSites]
  simpa using scale_buffer hz one_pos he

def twiceRaised (A : Motion) (s : ℝ) (z : Points n) :=
  mapped (extend A) z + plane (height s) (0:Sites n)

def push (A : Motion) (x : Sites n) : Sites n := chart A.val ∘ x

lemma vertical_zero (x : Sites n) : plane (height 0) x = realSites x := by simp [plane_eq,height]

lemma twice_zero (A : Motion) (z : Points n) : twiceRaised A 0 z = mapped (extend A) z := by
  simp [twiceRaised,vertical_zero,show realSites (0:Sites n) = 0 by
    funext i; simp [realSites]]

lemma twice_real (A : Motion) (s : ℝ) (x : Sites n) :
    twiceRaised A s (realSites x) = plane (height s) (push A x) := by
  have h : mapped (extend A) (realSites x) = realSites (push A x) := funext fun _ => real_act _ _
  rw [twiceRaised,h,plane_eq,plane_eq,show realSites (0:Sites n) = 0 by
    funext i; simp [realSites],zero_add]

def regular (A : Motion) (K : Set (Sites n)) := ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K,
  valid (extend A) (plane (height t) x) ∧ normalHeight A t x ∈ buffer n (1/4)

variable {K : Set (Sites n)}

lemma regular.real (h : regular A K) (hx : x ∈ K) :
    valid (extend A) (realSites x) := by
  simpa only [vertical_zero] using (h 0 (left_mem_Icc.mpr zero_le_one) x hx).1

lemma regular.positive (h : regular A K) (hx : x ∈ K) (i : Fin n) :
    0 < denominator A.val (x i) := by
  simpa only [realSites,Function.comp_apply,real_denom,Complex.ofReal_re] using h.real hx i

lemma regular.image (h : regular A K) (hx : x ∈ K) (ht : t ∈ Ioc (0:ℝ) 1) :
    mapped (extend A) (plane (height t) x) ∈ buffer n (t*(1/4)) :=
  scale_buffer (h _ (Ioc_subset_Icc_self ht) _ hx).2 ht.1
    (height_image (h _ (Ioc_subset_Icc_self ht) _ hx).1)

lemma regular.double (h : regular A K) (hx : x ∈ K) (ht : t ∈ Ioc (0:ℝ) 1) (hs : 0 ≤ s) :
    twiceRaised A s (plane (height t) x) ∈ buffer n (t*(1/4)) := by
  rcases hs.eq_or_lt with h₀|h₀
  · rw [← h₀,twice_zero]
    exact h.image hx ht
  simpa only [add_zero] using! add_buffer (h.image hx ht) (plane_mem (0:Sites n)
    (w := height s) (by simpa))

lemma regular.double_mem (h : regular A K) (hx : x ∈ K) (ht : t ∈ Ioc (0:ℝ) 1) (hs : 0 ≤ s) :
    twiceRaised A s (plane (height t) x) ∈ buffer n 0 :=
  buffer_mono (mul_nonneg ht.1.le (by norm_num)) (h.double hx ht hs)

lemma regular.image_mem (h : regular A K) (hx : x ∈ K) (ht : t ∈ Ioc (0:ℝ) 1) :
    mapped (extend A) (plane (height t) x) ∈ buffer n 0 :=
  buffer_mono (mul_nonneg ht.1.le (by norm_num)) (h.image hx ht)

lemma twice_cont {X : Type} [TopologicalSpace X] {s : X → ℝ} {z : X → Points n} {x : X}
    (hs : ContinuousAt s x) (hz : ContinuousAt z x) (ha : valid (extend A) (z x)) :
    ContinuousAt (fun u => twiceRaised A (s u) (z u)) x :=
  ((mapped_analytic ha).continuousAt.comp hz).add
    (verticalPoint_cont.continuousAt.comp (f := fun u => (s u,(0:Sites n)))
      (hs.prodMk_nhds continuousAt_const))

end
end ConformalQFT.Spacetime.Projective
