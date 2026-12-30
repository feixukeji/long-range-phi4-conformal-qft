import ConformalQFT.MovingCone
import ConformalQFT.MovingShoot

/-! Follow the real mesh recursion up to the first exit of the mass
coordinate. The summable drift is charged to a scale-dependent bound
on the quartic coordinate. -/
namespace ConformalQFT.Lattice.Moving
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

structure System where
  F : ℝ → ℝ
  L : ℕ
  odd : Odd L
  ε : ℝ
  κ : ℝ
  c : ℝ
  P : ℕ → Measure Sm

namespace System

def stage (w : System) (g : ℝ) (k : ℕ) : Stage :=
  ⟨w.F,w.L,w.ε,w.κ,w.c,k,reference w.F w.L w.ε g k,weight w.F w.L w.ε g k⟩

def step (w : System) (k : ℕ) (u : State) : State :=
  advance w.F (power w.ε) w.odd k (w.P k) u

def run (w : System) (g m : ℝ) : ℕ → State
  | 0 => bare 6 (by decide) g m
  | k+1 => w.step k (run w g m k)

def observed (w : System) (g : ℝ) (k : ℕ) (m : ℝ) :=
  (w.stage g k).mass (w.run g (m*(w.stage g 0).m) k)

def margin (w : System) (k : ℕ) := (3-2*spacing w.L k)/128

variable {w : System} {G N g m m' : ℝ} {k : ℕ}

lemma successor (w : System) (g : ℝ) (k : ℕ) : w.stage g (k+1) = (w.stage g k).next := by
  simp only [stage,Stage.next,Stage.follow,weight,reference,center,Stage.r,Stage.a,Stage.b]
  congr 1
  ring

lemma observed_zero (he : 0 < (w.stage g 0).e) (m : ℝ) : w.observed g 0 m = m := by
  simp only [observed,Stage.mass,run,bare,Complex.ofReal_re,mul_div_cancel_right₀ _
    (Stage.m_pos he).ne']

lemma margin_mem (w : System) (k : ℕ) : w.margin k ∈ Icc (1/128:ℝ) (1/32) := by
  have hl : (1:ℝ) ≤ w.L := by exact_mod_cast w.odd.pos
  have h : spacing w.L k ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold spacing; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hl)⟩
  unfold margin
  constructor <;> linarith [h.1,h.2]

lemma margin_step (h : (w.stage g k).Range G) :
    (w.stage g k).gain*w.margin k + (w.stage g k).loss ≤ w.margin (k+1) := by
  have hl : (2:ℝ) ≤ w.L := by exact_mod_cast (show 2 ≤ w.L from le_trans (by decide) h.1)
  have hl' : 0 < (w.L:ℝ) := by linarith
  have hj : 2*spacing w.L (k+1) ≤ spacing w.L k := by
    rw [spacing,spacing,pow_succ,mul_inv_rev,← mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      (by rw [← div_eq_mul_inv]; exact (div_le_one hl').mpr hl)
  have he := mul_nonneg (sub_nonneg.mpr h.gain_mem.2)
    (sub_nonneg.mpr (w.margin_mem k).1)
  change _ + ((1-(w.stage g k).gain)/128 + spacing w.L k/128) ≤ _
  unfold margin at *
  linarith only [he,hj]

/-- Track the nonmass coordinates while the normalized mass has
remained in the interval used for shooting. -/
theorem track
    (hr : ∀ j, (w.stage g j).Range G)
    (ht : ∀ j, (w.stage g j).Estimates N (w.step j))
    (hs : stays (w.observed g) (1/8) k m) :
    let s := w.stage g k
    let u := w.run g (m*(w.stage g 0).m) k
    u.IsReal w.L 0 ∧ s.Ball (1/8) u ∧ ‖u.g-(s.x:ℂ)‖ ≤ w.margin k*s.q ∧ s.RBall (1/64) u.R := by
  induction k with
  | zero =>
    intro s u
    have he := (hr 0).epos
    have hreal : u.IsReal w.L 0 := by simp [u,run,Input.IsReal,bare]
    have hg : ‖u.g-(s.x:ℂ)‖ = 0 := by
      change ‖(g:ℂ)-(g:ℂ)‖ = 0
      simp
    have hm : ‖u.m‖ ≤ 1/8*s.m := by
      rw [Stage.norm_mass he hreal]
      exact mul_le_mul_of_nonneg_right (hs 0 le_rfl) (Stage.m_pos he).le
    have hz : s.RBall (1/64) u.R := s.zero_RBall _
    have hq := (Stage.q_pos he).le
    rw [hg]
    exact ⟨hreal,⟨s.bare_regular rfl _ _,hg.trans_le (mul_nonneg (by norm_num) hq),hm,
      hz.mono he (by norm_num)⟩,mul_nonneg (le_trans (by norm_num) (w.margin_mem 0).1) hq,hz⟩
  | succ k ih =>
    have hprev : stays (w.observed g) (1/8) k m :=
      fun j hj => hs j (Nat.le_succ_of_le hj)
    obtain ⟨hreal,hball,hg,_⟩ := ih hprev
    let s := w.stage g k
    let u := w.run g (m*(w.stage g 0).m) k
    have H := hr k
    have hb := hball.mono H.epos (by norm_num : (1:ℝ)/8 ≤ 2)
    obtain ⟨hreg,hR,_,_,_,hre⟩ := (ht k).1 u hb
    have hr' := hre hreal
    have hq := Stage.q_pos H.npos
    have hg' : ‖(w.step k u).g-(s.next.x:ℂ)‖ ≤ w.margin (k+1)*s.next.q := by
      apply (div_le_iff₀ hq).mp
      exact (Stage.growth H (ht k) hb).1.trans ((add_le_add
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ (Stage.q_pos H.epos)).mpr hg)
          H.gain_mem.1) le_rfl).trans (margin_step H))
    have hmass := hs (k+1) le_rfl
    simp only [observed,successor,run] at hmass
    have hm : ‖(w.step k u).m‖ ≤ 1/8*s.next.m := by
      rw [Stage.norm_mass H.npos hr']
      exact mul_le_mul_of_nonneg_right hmass (Stage.m_pos H.npos).le
    rw [successor,run]
    exact ⟨hr',⟨hreg,hg'.trans (mul_le_mul_of_nonneg_right
      ((w.margin_mem (k+1)).2.trans (by norm_num)) hq.le),hm,hR.mono H.npos (by norm_num)⟩,
      hg',hR⟩

theorem compare_until
    (hr : ∀ j, (w.stage g j).Range G)
    (ht : ∀ j, (w.stage g j).Estimates N (w.step j))
    (hne : m ≠ m') (hs : ∀ j < k, |w.observed g j m| ≤ 1/8)
    (hs' : ∀ j < k, |w.observed g j m'| ≤ 1/8) :
    let p := |w.observed g k m' - w.observed g k m|
    let u := w.run g (m*(w.stage g 0).m) k
    let v := w.run g (m'*(w.stage g 0).m) k
    0 < p ∧ p ≤ (2*(w.L:ℝ)^2+1)^k * |m'-m| ∧ (w.stage g k).Near p u v := by
  induction k with
  | zero =>
    rw [observed_zero (hr 0).epos,observed_zero (hr 0).epos,pow_zero,one_mul]
    intro p u v
    refine ⟨abs_pos.mpr (sub_ne_zero.mpr hne.symm),le_rfl,?_,?_⟩
    · change ‖(g:ℂ)-g‖ ≤ p*(w.stage g 0).q
      rw [sub_self,norm_zero]
      exact mul_nonneg (abs_nonneg _) (Stage.q_pos (hr 0).epos).le
    · change (w.stage g 0).RBall p ((0:Rem)-0)
      rw [sub_zero]
      exact Stage.zero_RBall ..
  | succ k ih =>
    obtain ⟨hp,hub,hd⟩ := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
      (fun j hj => hs' j (Nat.lt_succ_of_lt hj))
    obtain ⟨hu,hbu,_,_⟩ := track hr ht (k := k) (m := m) (fun j h => hs j (Nat.lt_succ_of_le h))
    obtain ⟨hv,hbv,_,_⟩ := track hr ht (k := k) (m := m') (fun j h => hs' j (Nat.lt_succ_of_le h))
    have h₁ : (1:ℝ)/8 ≤ 1/4 := by norm_num
    obtain ⟨hlo,hhi,hnear⟩ := Stage.cone (hr k) (ht k) (hbu.mono (hr k).epos h₁)
      (hbv.mono (hr k).epos h₁) hu hv hd hp
    simp only [observed,successor,run,pow_succ' (2*(w.L:ℝ)^2+1),mul_assoc]
    exact ⟨(mul_pos (by norm_num) hp).trans_le hlo,hhi.trans
      (mul_le_mul_of_nonneg_left hub (by change 0 ≤ 2*(w.L:ℝ)^2+1; positivity)),hnear⟩

end System
end
end ConformalQFT.Lattice.Moving
