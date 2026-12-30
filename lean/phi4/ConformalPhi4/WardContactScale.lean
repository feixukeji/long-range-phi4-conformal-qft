import ConformalPhi4.WardContactSteps

/-! Homogeneity in the insertion only. The source and the time
indices are unchanged, even when the multiplier is negative. -/
open MeasureTheory Filter Topology
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 1300000
variable {K s r L R z : ℝ} {odd : Bool} {m : ℕ} {c b e v : ℕ → ℝ}

lemma Source.rescale (h : Source K s r c b e) (a : ℝ) :
    Source K s r (fun i => a*c i) (fun i => |a| * b i) (fun i => |a| * e i) := by
  have ha := abs_nonneg a
  refine ⟨⟨fun i => mul_nonneg ha (h.nonneg i),fun i => ?_,fun i => ?_⟩,
    fun i => mul_nonneg ha (h.even_nonneg i),
    fun i => mul_le_mul_of_nonneg_left (h.even_le i) ha,fun i => ?_,fun i => ?_⟩
  · rw [← mul_sub,abs_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.increment i) ha).trans_eq (by ring)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.contract i) ha).trans_eq (by ring)
  · rw [← mul_sub,abs_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.parity i) ha).trans_eq (by ring)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.project i) ha).trans_eq (by ring)

lemma Joined.rescale {i n : ℕ} {E B : ℝ} (h : Joined K s r i n E B z) (a : ℝ) :
    Joined K s r i n (|a| * E) (|a| * B) (a*z) := by
  obtain ⟨c,b,e,H,h₀,h₁,h₂,hb,he,hz⟩ := h
  have ha := abs_nonneg a
  refine ⟨_,_,_,H.rescale a,by rw [h₀,mul_zero],fun k => ?_,fun k => ?_,
    mul_le_mul_of_nonneg_left hb ha,mul_le_mul_of_nonneg_left he ha,?_⟩
  · rw [← mul_sub,abs_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h₁ k) ha).trans_eq (by ring)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h₂ k) ha).trans_eq (by ring)
  rw [← mul_sub,abs_mul]; exact mul_le_mul_of_nonneg_left hz ha

lemma Pieces.rescale {i : ℕ} {w w' d c b e : ℝ} (h : Pieces K s r i m odd w d c b e z)
    (a : ℝ) (hw : |a| * w ≤ w') (hs : 0 ≤ s) (hb : 0 ≤ b) (he : 0 ≤ e) :
    Pieces K s r i m odd w' d c b e (a*z) := by
  obtain ⟨p,q,t,u,v,w₀,hp,hq,ht,hu,hv,hw₀,hj⟩ := h
  have h₁ {x y : ℝ} (hx : x ≤ w*y) (hy : 0 ≤ y) : |a| * x ≤ w'*y :=
    (mul_le_mul_of_nonneg_left hx (abs_nonneg a)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hw hy))
  refine ⟨|a| *p,|a| *q,|a| *t,|a| *u,|a| *v,|a| *w₀,h₁ hp (abs_nonneg _),h₁ hq he,
    h₁ ht (by positivity),h₁ hu (by positivity),h₁ hv hb,h₁ hw₀ (by positivity),?_⟩
  simpa only [mul_add,mul_ite] using hj.rescale a

def Contact.rescale (H : Contact K s r L R odd m c b e v z) (p : Budget K s r) (h : Source K s r c b e) (a : ℝ)
    {v' : ℕ → ℝ} (hv : ∀ i, |a| * v i ≤ v' i) :
    Contact K s r L R odd m c b e v' (a*z) := by
  have hV (i) : |a| * (K * v i * reach L R i) ≤ K * v' i * reach L R i := by
    have hr : 0 ≤ reach L R i := by unfold reach; positivity
    exact (by ring : |a| * (K*v i*reach L R i) = K*(|a| *v i)*reach L R i).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv i) p.kn) hr)
  refine ⟨H.sep,H.persists,(fun i => a*H.a i),H.Z,H.src,H.denom,H.lower,H.den,
    (fun i => a*H.pair i),(fun i => a*H.single i),(fun i => a*H.vacuum i),
    (fun i hi => by rw [H.absent i hi,mul_zero]),(fun i hi => by rw [H.no_source i hi,mul_add]),
    ?_,?_,?_,H.end_unit,(by rw [H.end_eval]),?_⟩
  · convert (H.shift.rescale a).mono (hV 0) (hV 0) using 1
    ring
  · intro i hi hs
    obtain ⟨r₀,r₁,r₂,j,he,hj⟩ := H.before i hi hs
    refine ⟨r₀,a*r₁,r₂,a*j,?_,?_⟩
    · linear_combination a*he
    convert hj.rescale a (hV i) p.pos.le (h.nonneg i) (h.even_nonneg i) using 1
    ring
  · intro i hi hs
    obtain ⟨t,he,hj⟩ := H.after i hi hs
    refine ⟨a*t,by rw [he]; ring,?_⟩
    convert hj.rescale a (hV i) p.pos.le (h.nonneg i) (h.even_nonneg i) using 1
    ring
  · rw [show a*H.pair m - H.src m*(a*H.vacuum m) =
        a*(H.pair m-H.src m*H.vacuum m) by ring,abs_mul]
    exact (mul_le_mul_of_nonneg_left H.connected (abs_nonneg _)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hV m) (h.even_nonneg m)))

end ConformalPhi4.Abstract
end
