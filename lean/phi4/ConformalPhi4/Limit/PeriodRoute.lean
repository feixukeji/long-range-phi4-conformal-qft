import ConformalPhi4.Limit.RatioLimit
import ConformalPhi4.Volume.FrontRatio

/-! 甲的有限体积递推，末层在任意周期光滑场处取值。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical
open BMS.FluctuationLaw (smearSource)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {B : Finset Blk}
  {j : E3 → ℝ} {φ : Sm} {q m n : ℕ} {w : Volume.Sequence} {k : Data A}

theorem marked_at (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g μ)
    (hq : 29 ≤ q+3) (hp : φ ∈ periodicSet ↑(q+3:ℕ))
    (n m : ℕ) {u : Activities (sideAt P.L q m)} (hb : IsPoly P.L 0 B)
    (hj : Located B j) (hu : Volume.Controlled (2*P.κ) u) (hy : Carries u B) :
    Route A q m (fun ζ => density₁ (sideAt P.L q m) A g μ n j u (shrink A m φ + ζ))
      (gainAll A q m j * emptyVac A g μ q n m * density₁ (q+3) A g μ (n+m)
        (sourceAt P.L (scalingDimension ε) j m) (forward A g μ q m n j u) φ) := by
  induction m generalizing n j B with
  | zero =>
    rw [Route,shrink_zero,add_zero,gainAll,emptyVac,one_mul,one_mul,forward]; rfl
  | succ m ih =>
    have ha := hq.trans (sideAt_ge P.odd.pos q m)
    obtain ⟨y,hY⟩ := hb.1.1
    have hs := hy.source P.odd hj
    have hw := (torusOne_controlled ha hc n room.triple he hu hj.1 hs).mono
      (by linarith [P.κp] : P.κ ≤ 2*P.κ)
    have H := ih (n+1) (next_poly (P := P) P.odd hb) (hj.next P.odd (scalingDimension ε))
      hw (hy.one A g μ n j)
    have eq (a b c d e : ℂ) : a*b*(c*d)*e = a*c*(b*d*e) := by ring
    rw [gainAll,emptyVac,forward,source_start,show n+(m+1)=n+1+m by omega,eq]
    exact early_step A hp H (fun _ ht => int₁ ha hc n room.triple he ht hu hj.1 hs (hy y hY))
      (fun _ ht => density₁_step ha hc n room.triple he ht hu hj.1 hs (hy y hY))

def atRatio (A : D.Dynamics P ε) (g μ : ℝ) (q n : ℕ) (u : Activities (q+3)) (φ : Sm) :=
  ∑ X, u X φ * ratio (siteWeight (q+3) A g μ n φ)
    (atField (torusK A g μ n (q+3)) φ) X

lemma ratio_at (A : D.Dynamics P ε) (g μ : ℝ) (q n : ℕ) (u : Activities (q+3)) (φ : Sm)
    (j : E3 → ℝ) :
    density₁ (q+3) A g μ n j u φ / density₀ (q+3) A g μ n φ =
      Complex.exp (smearSource j φ : ℂ) * atRatio A g μ q n u φ := by
  rw [density₁,density₀,mul_div_assoc,marked_ratio]; rfl

def lastSeries (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (j : E3 → ℝ)
    (w : Volume.Sequence) : ℕ → Volume.Sequence
  | 0 => w
  | i+1 => seqOne A g μ (n+i) (sourceAt P.L (scalingDimension ε) j i) (lastSeries A g μ n j w i)

lemma last_forward (A : D.Dynamics P ε) (g μ : ℝ) (n q : ℕ)
    (j : E3 → ℝ) (w : Volume.Sequence) (m i : ℕ) :
    forward A g μ q m (n+i) (sourceAt P.L (scalingDimension ε) j i)
      (lastSeries A g μ n j w i (sideAt P.L q m)) = lastSeries A g μ n j w (i+m) (q+3) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [forward,show i+(m+1) = i+1+m by omega,← ih (i+1),sourceAt_succ,lastSeries,Nat.add_assoc n i 1]
    rfl

theorem marked_ratio_at (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g μ)
    (hq : 29 ≤ q+3) (hp : φ ∈ periodicSet ↑(q+3:ℕ))
    (n m : ℕ) (hb : IsPoly P.L 0 B)
    (hj : Located B j) (hu : Volume.Controlled (2*P.κ) (w (sideAt P.L q m)))
    (hy : Carries (w (sideAt P.L q m)) B) :
    Volume.run A q m (fun ζ => density₁ (sideAt P.L q m) A g μ n j
      (w (sideAt P.L q m)) (shrink A m φ + ζ)) /
    Volume.run A q m (early A q m (bulkF A g μ n) φ) =
      gainAll A q m j * (Complex.exp (smearSource (sourceAt P.L (scalingDimension ε) j m) φ : ℂ) *
        atRatio A g μ q (n+m) (lastSeries A g μ n j w m (q+3)) φ) := by
  have e := last_forward A g μ n q j w m 0
  rw [Nat.add_zero n,Nat.zero_add m] at e
  have e' : forward A g μ q m n j (w (sideAt P.L q m)) = lastSeries A g μ n j w m (q+3) := e
  rw [(marked_at room he hc hq hp n m hb hj hu hy).value,
    (early_bulk room he hc hq hp n m).value,e',mul_assoc,mul_div_assoc,
    mul_div_mul_left _ _ (emptyVac_ne A g μ q n m),ratio_at]

lemma fits_final (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g μ)
    (n m : ℕ) (hw : Fits A B w k) (hj : Located B j) :
    Fits A (regionAt P.L B m) (lastSeries A g μ n j w m) (propagate A g μ n j k m) := by
  induction m with
  | zero => exact hw
  | succ i ih =>
    rw [regionAt_succ,propagate,lastSeries]
    exact ih.one room he hc (n+i) (hj.iterate P.odd _ i)

end
end ConformalPhi4.Limit
