import ConformalPhi4.Abstract.Columns
import ConformalPhi4.Abstract.Contact
import ConformalPhi4.Abstract.Calibration
import ConformalPhi4.Abstract.Probe
import ConformalPhi4.Abstract.Tangent
import ConformalPhi4.Abstract.Dilation
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

open Dichotomy

/-- Parameter checks at a single L, ε. -/
structure Range (L Δ ε : ℝ) : Prop where
  large : 1 < L
  positive : 0 < ε
  cap : ε ≤ 1/5
  dim : Δ = (3-ε)/4

variable {L Δ ε : ℝ}

lemma Range.small (p : Range L Δ ε) : ε < 1 := by linarith [p.cap]
lemma Range.moment (p : Range L Δ ε) : 4 < 3+2*Δ-3*η := by
  unfold η; linarith [p.cap,p.dim]
lemma Range.ir (p : Range L Δ ε) : L * (rate L Δ * rate L Δ) < 1 := by
  have hL := zero_lt_one.trans p.large
  unfold rate
  rw [← Real.rpow_add hL,mul_comm,← Real.rpow_add_one hL.ne']
  exact Real.rpow_lt_one_of_one_lt_of_neg p.large (by linarith [p.moment,show 0 < η by norm_num [η]])

/-- The centering convention is fixed once for all x.  A is the loss for
reading the physical N_h from the coordinates (it may depend on ε). -/
def Runs (L Δ : ℝ) (odd : Bool) (orbit : ℕ → ℝ)
    (Y : ℕ → ℕ → R3 → ℝ) : Prop :=
  ∃ K A : ℝ, Budget K (shell L Δ) (rate L Δ) ∧ 0 ≤ A ∧
    ∀ N m x,
      ∃ c b e : ℕ → ℝ, Source K (shell L Δ) (rate L Δ) c b e ∧ |c 0| + b 0 ≤ K ∧
        Nonempty (Contact K (shell L Δ) (rate L Δ) L ‖x‖ odd m c b e (fun i => A * orbit (N+i)) (Y N m x))

variable (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]

structure OddInput (L Δ ε : ℝ) where
  T : ℕ → Module.End ℝ (ℝ × X)
  v : ℝ × X
  d : ℝ
  h : ℝ
  columns : OddColumns T (shell L Δ) d h
  gap : Gap (shell L Δ) d h (ε^(1/3:ℝ))
  rem : h+d ≤ L^(-3*Δ+2*η)
  probe : ℕ → (ℝ × X) →ₗ[ℝ] ℝ
  calibration : ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ (∀ i x, |probe i x| ≤ K * ‖x‖) ∧
    Reading .odd ε (fun i => probe i (e X)) (c + K*ε^(1/3:ℝ))
  ibp : ∃ (a b : ℕ → ℝ) (B : ℝ), (∀ i, |a i| + |b i| ≤ B) ∧
    ∀ i, a i = b i - (L^(3-Δ))^i * probe i (it T i v)
  separation : (L^(3-Δ))⁻¹ < shell L Δ / 2

structure EvenInput (L Δ ε : ℝ) (J : ℕ → ℕ → Test → ℝ) where
  T : ℕ → Module.End ℝ (ℝ × ℝ × X)
  v : ℝ × ℝ × X
  d : ℝ
  h : ℝ
  columns : EvenColumns T (L^(-2*Δ)) (L^(-4*Δ)) d h
  gap₂ : Gap (L^(-2*Δ)) (2*L^(-4*Δ)) h (ε^(1/3:ℝ))
  gap₄ : Gap (L^(-4*Δ)) (d+h) (2*h) (ε^(1/3:ℝ))
  rem : 2*h+(d+h) ≤ L^(-(7/2:ℝ)+2*η)
  faster : L^(-(7/2:ℝ)+2*η) ≤ (1-ε)/L^3
  separation : (1-ε)/L^3 < L^(-2*Δ)/2
  f₁ : Test
  support : HasCompactSupport f₁
  probe : ℕ → (ℝ × ℝ × X) →ₗ[ℝ] ℝ
  calibration : ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ (∀ i x, |probe i x| ≤ K * ‖x‖) ∧
    Reading .quadratic ε (fun i => probe i (e (ℝ × X))) (c + K*ε^(1/3:ℝ)) ∧
    Reading .quartic ε (fun i => probe i (0,1,0)) (c + 2*K*ε^(1/3:ℝ))
  center : ∀ i, J (i+1) 1 f₁ = (L^3)^(i+1) * probe i (it T i v)

/-- The raw mass and nonmass responses are estimated separately.
S includes only the nonmass coordinates, in physical units. -/
structure MassInput {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ρ err : ℝ} {J : ℕ → ℕ → Test → ℝ} (u : Bulk V ε ρ err J) where
  f₀ : Test
  support : HasCompactSupport f₀
  S : ℝ × V → ℝ
  D : ℝ
  τ : ℝ
  dn : 0 ≤ D
  tn : 0 ≤ τ
  zero : S (e V) = 0
  drift : ∀ i x, ‖x.2‖ ≤ |x.1| → S (u.T i x) ≤ S x + D*|x.1|
  separation : τ+D ≤ τ*ρ
  calibration : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    Reading .quadratic ε (fun n => -u.test support 1 n (e V)) (c+C*τ) ∧
    ∀ n x, |u.test support 1 n (x-x.1 • e V)| ≤ C*S x

/-- Data for either choice of conformal vector field. -/
structure Ends (L Δ : ℝ) (σ : R3 → ℝ) (f : Test) (W : ℕ → ℕ → ℝ)
    (T : ℕ → ℕ → R3 → ℝ) (oddOrbit : ℕ → ℝ) where
  kernel : R3 → ℝ
  integrable : Integrable kernel
  range : ∀ x, 1 < ‖x‖ → kernel x = 0
  V : ℕ → ℕ → R3 → ℝ
  odd : Runs L Δ true oddOrbit V
  cut : Cut L Δ σ f kernel W T V
  ir : ∃ K : ℝ, Budget K (shell L Δ) (rate L Δ) ∧ Infrared K (shell L Δ) (rate L Δ) L cut.ir

variable {X}
lemma OddInput.step (o : OddInput X L Δ ε) : OneStep o.T (shell L Δ) o.d o.h := o.columns.step
lemma EvenInput.step {J : ℕ → ℕ → Test → ℝ} (o : EvenInput X L Δ ε J) :
    TwoStep o.T (L^(-2*Δ)) (L^(-4*Δ)) o.d o.h := o.columns.step

def OddInput.orbit (o : OddInput X L Δ ε) (n : ℕ) := ‖it o.T n o.v‖
def EvenInput.orbit {J : ℕ → ℕ → Test → ℝ} (o : EvenInput X L Δ ε J) (n : ℕ) :=
  ‖it o.T n o.v‖

/-- The finite bare norm is absorbed in the constant A of Runs, so the
zeroth slot needs only the number one. -/
def EvenInput.envelope {J : ℕ → ℕ → Test → ℝ} (o : EvenInput X L Δ ε J) : ℕ → ℝ
  | 0 => 1
  | i+1 => o.orbit i

/-- All test-dependent estimates here are quantified *after* the spectral
and probe margins. There is no smallness condition depending on an arbitrary f. -/
structure WardInput (X Y V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L Δ ε : ℝ) where
  J : ℕ → ℕ → Test → ℝ
  ρ : ℝ
  err : ℝ
  bulk : Bulk V ε ρ err J
  mass : MassInput bulk
  odd : OddInput X L Δ ε
  even : EvenInput Y L Δ ε J
  point : Test → ℕ → ℕ → R3 → ℝ
  measurable : ∀ f : Test, HasCompactSupport f → ∀ n m, AEStronglyMeasurable (point f n m) volume
  integral : ∀ f : Test, HasCompactSupport f → ∀ N m, J N m f = ∫ x, point f N m x
  centered : ∀ f : Test, HasCompactSupport f →
    Runs L Δ false even.envelope (fun n m x => point f n m x / (L^3)^n)
  dilW : Test → ℕ → ℕ → ℝ
  bounded : ∃ B : ℝ, ∀ n, |dilW mass.f₀ n 1| ≤ B
  dilation : ∀ f : Test, HasCompactSupport f →
    Ends L Δ (fun _ => 1) f (dilW f) (point f) odd.orbit
  specialW : R3 → Test → ℕ → ℕ → ℝ
  special : ∀ b (f : Test), HasCompactSupport f →
    Ends L Δ (fun x => 2 * ⟪b,x⟫) f (specialW b f) (point f) odd.orbit

/-- Joint exponential moment convergence also works when no inner limit is known. -/
def Along (ν : Measure (Field R3)) (f g : Test) (W : ℕ → ℕ → ℝ) : Prop :=
  ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
    Tendsto (fun n => W n (m n)) atTop
      (𝓝 ((∫ φ, φ g * Real.exp (φ f) ∂ν) / ∫ φ, Real.exp (φ f) ∂ν))

lemma along_of_joint {ν : Measure (Field R3)} {f g : Test} {W : ℕ → ℕ → ℝ}
    (h : Tendsto (Function.uncurry W) atTop
      (𝓝 ((∫ φ, φ g * Real.exp (φ f) ∂ν) / ∫ φ, Real.exp (φ f) ∂ν))) :
    Along ν f g W :=
  ⟨id,tendsto_id,h.comp (tendsto_atTop.2 fun k : ℕ × ℕ =>
    eventually_atTop.2 ⟨max k.1 k.2,fun i hi => show k ≤ (i,i) from
      ⟨(le_max_left _ _).trans hi,(le_max_right _ _).trans hi⟩⟩)⟩

structure Convergence {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : WardInput X Y V L Δ ε) (ν : Measure (Field R3)) where
  exp : HasExp ν
  dilation : ∀ f : Test, HasCompactSupport f →
    DilationMoments ν Δ f (fun t => u.dilW (scale Δ t f))
  special : ∀ (b : R3) (f g : Test), HasCompactSupport f →
    (∀ x, g x = deltaStar Δ b f x) → Moments ν f g (u.specialW b f) ∨ Along ν f g (u.specialW b f)

end ConformalPhi4.Abstract
