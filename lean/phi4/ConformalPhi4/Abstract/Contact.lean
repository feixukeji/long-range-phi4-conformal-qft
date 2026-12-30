import ConformalPhi4.Abstract.Response
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

variable {K s r L R z : ℝ} {odd : Bool} {m : ℕ}
  {c b e v : ℕ → ℝ}

/-- Local contributions sorted by the parity of the source factor before
propagation. Costs are at the output scale, with the distance gain still present. -/
def Pieces (K s r : ℝ) (i m : ℕ) (odd : Bool) (w d a b e z : ℝ) : Prop :=
  ∃ u₁ u₂ u₃ u₄ v₁ v₂ : ℝ,
    u₁ ≤ w*|d| ∧ u₂ ≤ w*e ∧ u₃ ≤ w*(s^i*b) ∧ u₄ ≤ w*((s^i)^2*|a|) ∧
    v₁ ≤ w*b ∧ v₂ ≤ w*(s^i*|a|) ∧
    Joined K s r (i+1) (m-(i+1)) (if odd then v₁+v₂ else u₁+u₂+u₃+u₄)
      (u₁+u₂+u₃+u₄+(v₁+v₂)) z

/-- All entries are normalized evaluations with the remaining integrations
understood. R₀₀, R₀₁, R₁₀ are exactly the three intersection restrictions
from expanding a pair with unit components. -/
structure Contact (K s r L R : ℝ) (odd : Bool) (m : ℕ)
    (c b e v : ℕ → ℝ) (z : ℝ) where
  sep : ℕ → Prop
  persists : ∀ i, ¬sep i → ¬sep (i+1)
  a : ℕ → ℝ
  Z : ℕ → ℝ
  src : ℕ → ℝ
  denom : ℝ
  lower : 1 ≤ K * |denom|
  den : ∀ i ≤ m, denom = c i * Z i + src i
  pair : ℕ → ℝ
  single : ℕ → ℝ
  vacuum : ℕ → ℝ
  absent : ∀ i, ¬sep i → pair i = 0
  no_source : ∀ i < m, vacuum i = a i + vacuum (i+1)
  shift : Joined K s r 0 m (K * v 0 * reach L R 0) (K * v 0 * reach L R 0)
    (denom * z - (c 0 * single 0 + pair 0 - denom * vacuum 0))
  before : ∀ i < m, sep i →
    let d := c (i+1)-c i
    ∃ R₀₀ R₀₁ R₁₀ join : ℝ,
      c i * single i + pair i =
        c i * (single (i+1) + a i * Z (i+1)) +
        d * a i * (Z (i+1)-R₀₀) + d * (single (i+1)-R₀₁) +
        a i * (src (i+1)-R₁₀) + pair (i+1) + join ∧
      Pieces K s r i m odd (K * v i * reach L R i) d (c i) (b i) (e i)
        (join - d*a i*R₀₀ - d*R₀₁ - a i*R₁₀)
  after : ∀ i < m, ¬sep i →
    let d := c (i+1)-c i
    ∃ change : ℝ, single i = single (i+1) + a i * Z (i+1) + change ∧
      Pieces K s r i m odd (K * v i * reach L R i) d (c i) (b i) (e i)
        (-(d * (single (i+1) + a i * Z (i+1))) - a i * src (i+1) + c i * change)
  end_unit : Z m = 1
  end_eval : single m = vacuum m
  connected : |pair m - src m * vacuum m| ≤ K * v m * reach L R m * e m

namespace Contact
variable (u : Contact K s r L R odd m c b e v z)

def delta (i : ℕ) :=
  c i * u.single i + u.pair i - u.denom * u.vacuum i

lemma inputs (i : ℕ) (hi : i < m) :
    Pieces K s r i m odd (K * v i * reach L R i) (c (i+1)-c i) (c i) (b i) (e i)
      (u.delta i - u.delta (i+1)) := by
  have hd := u.den (i+1) hi
  unfold delta
  rw [u.no_source i hi]
  by_cases hs : u.sep i
  · obtain ⟨r₀,r₁,r₂,j,H,h⟩ := u.before i hi hs
    rw [H,hd]
    convert h using 1
    ring
  · obtain ⟨x,H,h⟩ := u.after i hi hs
    rw [u.absent i hs,u.absent (i+1) (u.persists i hs),H,hd]
    convert h using 1
    ring

def run : PairRun K s r L R odd m c b e v z where
  sep := u.sep
  persists := u.persists
  u := u.delta
  pair := u.pair
  single := u.single
  vacuum := u.vacuum
  denom := u.denom
  lower := u.lower
  absent := u.absent
  repr := fun _ => rfl
  shift := u.shift
  local_join i hi := by
    obtain ⟨x,y,z',a,p,q,hx,hy,hz,ha,hp,hq,h⟩ := u.inputs i hi
    obtain ⟨j,k,l,hs,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
    refine ⟨j,k,l,hs,h₀,h₁,h₂,h₃.trans ?_,h₄.trans ?_,h₅⟩
    · linarith
    · split <;> linarith
  terminal := by
    unfold delta
    rw [u.end_eval,u.den m le_rfl,u.end_unit]
    convert u.connected using 2
    ring

include u in
theorem estimate (p : Budget K s r) (h : Source K s r c b e) (h₀ : |c 0| + b 0 ≤ K)
    (hv : ∀ k, 0 ≤ v k) :
    |z| ≤ K * (PairRun.fee K s r + PairRun.fee K s r) *
      ∑ i ∈ Finset.range (m+1), v i * reach L R i * responseRate odd r ^ i :=
  u.run.response_bound p h h₀ hv
end Contact

lemma Joined.mono {i n : ℕ} {E B E' B' : ℝ} (h : Joined K s r i n E B z)
    (he : E ≤ E') (hb : B ≤ B') : Joined K s r i n E' B' z := by
  obtain ⟨c,b,e,p,hc,h₁,h₂,h₃,h₄,hz⟩ := h
  exact ⟨c,b,e,p,hc,h₁,h₂,h₃.trans hb,h₄.trans he,hz⟩

/-- Upper envelopes may be chosen after the one-step calculation. -/
def PairRun.enlarge (u : PairRun K s r L R odd m c b e v z)
    (p : Budget K s r) (h : Source K s r c b e) {w : ℕ → ℝ} (hw : ∀ i, v i ≤ w i) :
    PairRun K s r L R odd m c b e w z where
  sep := u.sep
  persists := u.persists
  u := u.u
  pair := u.pair
  single := u.single
  vacuum := u.vacuum
  denom := u.denom
  lower := u.lower
  absent := u.absent
  repr := u.repr
  shift := by
    have hk := p.kn
    have hR : 0 ≤ reach L R 0 := by unfold reach; positivity
    apply u.shift.mono <;> gcongr <;> exact hw _
  local_join i hi := by
    have hk := p.kn
    have hs := p.pos
    have hR : 0 ≤ reach L R i := by unfold reach; positivity
    have he := h.even_nonneg i
    have hb := h.nonneg i
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw i) hk) hR
    apply (u.local_join i hi).mono
    · exact mul_le_mul_of_nonneg_right H (by split <;> positivity)
    · exact mul_le_mul_of_nonneg_right H (by positivity)
  terminal := by
    have hk := p.kn
    have hR : 0 ≤ reach L R m := by unfold reach; positivity
    exact u.terminal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hw m) hk) hR) (h.even_nonneg m))
end ConformalPhi4.Abstract
