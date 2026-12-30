import ConformalPhi4.Abstract.Contact

/-! Assemble both contact regimes from a common step with the
intersection corrections already included. -/
namespace ConformalPhi4.Abstract
noncomputable section
variable {K s r L R z : ℝ} {odd : Bool} {m : ℕ} {c b e v : ℕ → ℝ}

def Contact.of_steps (sep : ℕ → Prop) (a Z src pair single vacuum : ℕ → ℝ)
    (denom : ℝ) (R₀₀ R₀₁ R₁₀ : ℕ → ℝ)
    (persists : ∀ i, ¬sep i → ¬sep (i+1))
    (lower : 1 ≤ K * |denom|)
    (den : ∀ i ≤ m, denom = c i * Z i + src i)
    (absent : ∀ i, ¬sep i → pair i = 0)
    (no_source : ∀ i < m, vacuum i = a i + vacuum (i+1))
    (shift : Joined K s r 0 m (K * v 0 * reach L R 0) (K * v 0 * reach L R 0)
      (denom * z - (c 0 * single 0 + pair 0 - denom * vacuum 0)))
    (step : ∀ i < m,
      Pieces K s r i m odd (K * v i * reach L R i) (c (i+1)-c i) (c i) (b i) (e i)
        (c i * single i + pair i -
          (c (i+1)*single (i+1) + pair (i+1) + a i * (c (i+1)*Z (i+1)+src (i+1)))))
    (end_unit : Z m = 1)
    (end_eval : single m = vacuum m)
    (connected : |pair m - src m * vacuum m| ≤ K * v m * reach L R m * e m) :
    Contact K s r L R odd m c b e v z where
  sep := sep
  persists := persists
  a := a
  Z := Z
  src := src
  denom := denom
  lower := lower
  den := den
  pair := pair
  single := single
  vacuum := vacuum
  absent := absent
  no_source := no_source
  shift := shift
  before i hi _ := by
    let d := c (i+1)-c i
    let cost := c i * single i + pair i -
      (c (i+1)*single (i+1) + pair (i+1) + a i*(c (i+1)*Z (i+1)+src (i+1)))
    refine ⟨R₀₀ i,R₀₁ i,R₁₀ i,cost + d*a i*R₀₀ i + d*R₀₁ i + a i*R₁₀ i,?_,?_⟩
    · unfold cost d; ring
    · convert step i hi using 1
      unfold cost d; ring
  after i hi ha := by
    have h := step i hi
    rw [absent i ha,absent (i+1) (persists i ha)] at h
    refine ⟨single i - (single (i+1)+a i*Z (i+1)),by ring,?_⟩
    convert h using 1
    ring
  end_unit := end_unit
  end_eval := end_eval
  connected := connected

end
end ConformalPhi4.Abstract
