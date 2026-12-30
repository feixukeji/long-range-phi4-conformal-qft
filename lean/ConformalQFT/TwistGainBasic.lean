import ConformalQFT.TwistedPrincipal
import ConformalPhi4.Volume.ShiftCost
import ConformalPhi4.WardBoundedTranslation

/-! Elementary nine-jet estimates for twisted directions. The local
seminorm is tested in every representative of a residue. -/
namespace ConformalQFT.Lattice
open ConformalPhi4 JetN

lemma scale_vanishing {g : ℝ → ℂ} {n d : ℕ} (hg : ContDiff ℝ n g)
    (hz : ∀ m < d, iteratedDeriv m g 0 = 0) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Jn n (fun s : ℝ => g (r*s)) 0 ≤ r^d * Jn n g 0 := by
  unfold Jn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have he := congrFun (iteratedDeriv_comp_const_smul
    (hg.of_le (by exact_mod_cast hmn) : ContDiff ℝ m g) r) 0
  rw [mul_zero] at he
  rw [he,norm_smul,norm_pow,Real.norm_eq_abs,abs_of_nonneg hr,mul_div_assoc]
  rcases lt_or_ge m d with h|h
  · simp [hz m h]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' h) (by positivity)

end ConformalQFT.Lattice

namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (reg siteG block rep reduce along)
noncomputable section
set_option maxHeartbeats 1200000

variable {a : ℕ} {h κ b c : ℝ} {X : Finset (Volume.Site a)} {φ f : Sm} {u v : Sm → ℂ}

namespace Gain

def Dir (h : ℝ) (X : Finset (Volume.Site a)) (f : Sm) :=
  twistedField a f ∧ ∀ x : Volume.Grid, reduce a x ∈ X → C2 x f ≤ h

lemma twisted_zero (T : ℝ) : twistedField T 0 := by
  intro x z
  change (0:ℝ) = _ * 0
  rw [mul_zero]

lemma twisted_mul {T : ℝ} (hf : twistedField T f) (r : ℝ) : twistedField T (r • f) := by
  intro x z
  change r * DCutoff.eval f _ = _ * (r * DCutoff.eval f _)
  rw [hf,mul_left_comm]

lemma Dir.zero (hh : 0 ≤ h) (X : Finset (Volume.Site a)) : Dir h X 0 :=
  ⟨twisted_zero _,fun _ _ => by simpa⟩

lemma Dir.line (hf : Dir h X f) (hp : twistedField a φ) (r : ℝ) :
    twistedField a (φ+r • f) := add_twisted hp (twisted_mul hf.1 r)

lemma reg_one (hk : 0 ≤ κ) (X : Finset (Volume.Site a)) (φ : Sm) : 1 ≤ reg κ X φ :=
  Finset.one_le_prod (fun i _ => Volume.siteG_one hk φ i)

lemma reg_mul (hk : 0 ≤ κ) (X : Finset (Volume.Site a)) (φ : Sm) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : reg κ X (t • φ) ≤ reg κ X φ := by
  refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
  have hh := BMS.reg_smul_le hk (restrictSmooth 6 (by decide) {block 0 (rep i)} φ) t ht
  rw [← map_smul,largeReg_restrictSmooth,largeReg_restrictSmooth,
    Finset.prod_singleton,Finset.prod_singleton] at hh
  exact hh

lemma reg_line (hk : 0 ≤ κ) (X : Finset (Volume.Site a)) (φ f : Sm) (s : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Metric.ball s 1, reg κ X (φ + t • f) ≤ C := by
  refine ⟨∏ i ∈ X, (siteG κ (φ+(s-1) • f) i + siteG κ (φ+(s+1) • f) i),fun t ht => ?_⟩
  refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
  let R := restrictSmooth 6 (by decide) {block 0 (rep i)}
  have hh := largeReg_line hk (R φ) (R f) (s := s) (t := t)
    (by rwa [Metric.mem_ball,Real.dist_eq] at ht)
  simp only [R,← map_smul,← map_add,largeReg_restrictSmooth,Finset.prod_singleton] at hh
  exact hh

end Gain
open Gain

namespace NineBound

lemma zero (h κ : ℝ) (X : Finset (Volume.Site a)) : NineBound h κ X 0 0 := by
  intro φ _ f _
  unfold along
  exact ⟨contDiff_const,by simp⟩

lemma mono (hu : NineBound h κ X u b) (hle : b ≤ c) : NineBound h κ X u c :=
  fun φ hp f hf => ⟨(hu φ hp f hf).1,(hu φ hp f hf).2.trans
    (mul_le_mul_of_nonneg_right hle (Volume.reg_pos ..).le)⟩

lemma size (hu : NineBound h κ X u b) (hh : 0 ≤ h) (hp : twistedField a φ) :
    ‖u φ‖ ≤ b * reg κ X φ := by
  refine le_trans ?_ (hu φ hp 0 (Dir.zero hh X)).2
  simpa only [along,zero_smul,add_zero] using norm_le_Jn 9 (along u φ 0) 0

lemma at_zero (hu : NineBound h κ X u b) (hh : 0 ≤ h) : ‖u 0‖ ≤ b := by
  simpa only [Volume.reg_zero,mul_one] using hu.size hh (twisted_zero a)

lemma time (hu : NineBound h κ X u b) (hp : twistedField a φ) (hf : Dir h X f) (t : ℝ) :
    Jn 9 (along u φ f) t ≤ b * reg κ X (φ+t • f) := by
  have he := Jn_shift 9 (along u φ f) t 0
  rw [add_zero] at he
  rw [← he]
  have h := (hu _ (hf.line hp t) _ hf).2
  unfold along at h ⊢
  simpa only [add_smul,add_assoc] using h

lemma sub (hu : NineBound h κ X u b) (hv : NineBound h κ X v c) :
    NineBound h κ X (fun ψ => u ψ - v ψ) (b+c) := by
  intro φ hp f hf
  obtain ⟨hd,hj⟩ := hu φ hp f hf
  obtain ⟨hd',hj'⟩ := hv φ hp f hf
  exact ⟨hd.sub hd',(Jn_sub_le hd hd' 0).trans (by rw [add_mul]; exact add_le_add hj hj')⟩

lemma smul (hu : NineBound h κ X u b) (z : ℂ) :
    NineBound h κ X (fun ψ => z * u ψ) (‖z‖*b) := by
  intro φ hp f hf
  obtain ⟨hd,hj⟩ := hu φ hp f hf
  refine ⟨contDiff_const.mul hd,?_⟩
  change Jn 9 (fun t => z * along u φ f t) 0 ≤ _
  rw [Jn_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hj (norm_nonneg z)

lemma sum {ι : Type} (S : Finset ι) {u : ι → Sm → ℂ} {B : ι → ℝ}
    (hu : ∀ i ∈ S, NineBound h κ X (u i) (B i)) :
    NineBound h κ X (fun ψ => ∑ i ∈ S, u i ψ) (∑ i ∈ S, B i) := by
  intro φ hp f hf
  have hd := fun i hi => (hu i hi φ hp f hf).1
  refine ⟨ContDiff.sum hd,(Jn_sum_le S hd 0).trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => (hu i hi φ hp f hf).2

end NineBound
end
end ConformalQFT.Lattice.Mesh.Quotient
