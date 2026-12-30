import ConformalQFT.MovingTrack

/-! Existence by nested intervals and uniqueness by the expanding cone.
The mass estimate is obtained from the actual recursion backwards. -/
namespace ConformalQFT.Lattice.Moving.System
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def Tuned (w : System) (g m : ℝ) := ∀ k : ℕ,
  let s := w.stage g k
  let u := w.run g m k
  u.IsReal w.L 0 ∧ s.Ball (1/8) u ∧ ‖u.g-(s.x:ℂ)‖ ≤ 1/32*s.q ∧ s.RBall (1/64) u.R

variable {w : System} {G N g g' m m' : ℝ}

theorem exists_tuned (hr : ∀ j, (w.stage g j).Range G)
    (ht : ∀ j, (w.stage g j).Estimates N (w.step j)) : ∃ m, w.Tuned g m := by
  have hcont := stays_continuous (m := w.observed g) (r := 1/8) (B := 2*(w.L:ℝ)^2+1)
    (fun k x y hx hy => by
      by_cases h : x = y
      · simp [h]
      exact (compare_until (k := k+1) hr ht h
        (fun j hj => hx j (Nat.le_of_lt_succ hj)) (fun j hj => hy j (Nat.le_of_lt_succ hj))).2.1)
  have err (k : ℕ) (x : ℝ) (hx : stays (w.observed g) (1/8) k x) :
      |w.observed g (k+1) x - (w.stage g k).multiplier * w.observed g k x| ≤ 1/64 := by
    obtain ⟨_,hb,_,_⟩ := track hr ht hx
    simp only [observed,successor,run]
    exact (Stage.growth (hr k) (ht k) (hb.mono (hr k).epos (by norm_num))).2
  have hl (k x) (hx : stays (w.observed g) (1/8) k x) (he : w.observed g k x = -(1/8)) :
      w.observed g (k+1) x ≤ -(1/8) := by
    have h := (abs_le.mp (err k x hx)).2
    rw [he] at h
    linarith only [h,(hr k).mult.1]
  have hu (k x) (hx : stays (w.observed g) (1/8) k x) (he : w.observed g k x = 1/8) :
      1/8 ≤ w.observed g (k+1) x := by
    have h := (abs_le.mp (err k x hx)).1
    rw [he] at h
    linarith only [h,(hr k).mult.1]
  obtain ⟨x,hx⟩ := shoot (by norm_num) (observed_zero (hr 0).epos) hcont hl hu
  refine ⟨x*(w.stage g 0).m,fun k => ?_⟩
  obtain ⟨hreal,hball,hg,hR⟩ := track hr ht (k := k) (m := x) (fun j _ => hx j)
  exact ⟨hreal,hball,hg.trans (mul_le_mul_of_nonneg_right (w.margin_mem k).2
    (Stage.q_pos (hr k).epos).le),hR⟩

theorem Tuned.quarter (h : w.Tuned g m) (hr : ∀ j, (w.stage g j).Range G) (j : ℕ) :
    (w.stage g j).Ball (1/4) (w.run g m j) := (h j).2.1.mono (hr j).epos (by norm_num)

theorem Tuned.mass_bound (h : w.Tuned g m) (hr : ∀ j, (w.stage g j).Range G)
    (ht : ∀ j, (w.stage g j).Estimates N (w.step j))
    (hN : 0 < N) (he : ∀ k, (w.stage g k).e ≤ 1) :
    ∀ k, ‖(w.run g m k).m‖ ≤ N*(w.stage g k).x^2 := by
  let a := (w.L:ℝ)^((3+w.ε)/2)
  have hl : (180:ℝ) ≤ w.L := (hr 0).large
  have ha : 8 ≤ a := by
    have hh : 0 < w.ε := (hr 0).2.1.1
    exact le_trans (by linarith : (8:ℝ) ≤ w.L) ((Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
  have hx (k) : 0 < (w.stage g k).x := (hr k).2.2.2.2.2.2.2.1
  have hstep (k) : (w.stage g (k+1)).x ≤ 2*(w.stage g k).x := by
    rw [successor]
    exact (mul_le_mul_of_nonneg_left ((hr k).rate_mem.2.trans (by norm_num : (5:ℝ)/4 ≤ 2))
      (hx k).le).trans_eq (mul_comm ..)
  have hb (k) : |(w.run g m k).m.re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ((h k).2.1.2.2.1.trans ?_)
    have h₁ : (w.stage g k).m ≤ 1 := Real.rpow_le_one (hr k).epos.le (he k) (by norm_num [ηB])
    linarith only [h₁]
  have hu (k) : |(w.run g m (k+1)).m.re - a*(w.run g m k).m.re| ≤ N*(w.stage g k).x^2 := by
    have h' := ((ht k).1 _ ((h k).2.1.mono (hr k).epos (by norm_num))).2.2.2.1
    have h'' := (Complex.abs_re_le_norm _).trans h'
    simp only [Stage.massError,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] at h''
    exact h''
  intro k
  have hh := mass_backward hN ha hx hstep hb hu k
  have heq : (↑(w.run g m k).m.re:ℂ) = (w.run g m k).m :=
    Complex.ext rfl (by rw [Complex.ofReal_im,(h k).1.2.1])
  rw [← heq,Complex.norm_real,Real.norm_eq_abs]
  exact hh

/-- Comparing two bare inputs with the same family of boxes controls
their initial mass difference by the initial quartic difference. -/
theorem initial_bound (hr : ∀ j, (w.stage g j).Range G)
    (ht : ∀ j, (w.stage g j).Estimates N (w.step j))
    (hu : w.Tuned g m) (hv : w.Tuned g' m')
    (hbox : ∀ j, (w.stage g j).Ball (1/4) (w.run g' m' j)) :
    |m'-m| ≤ (w.stage g 0).e^(1/2-ηB) * |g'-g| := by
  let u := w.run g m
  let v := w.run g' m'
  let p (k : ℕ) := |(w.stage g k).mass (v k) - (w.stage g k).mass (u k)|
  have hb (k) : p k ≤ 1/2 := (abs_sub ..).trans (by
    linarith only [Stage.abs_mass_le (hr k).epos (hbox k),
      Stage.abs_mass_le (hr k).epos (hu.quarter hr k)])
  let s := w.stage g 0
  have hep : 0 < s.e := (hr 0).epos
  have hm : |m'-m| = p 0 * s.m := by
    have hh := Stage.norm_gap (hr 0).epos (hu 0).1 (hv 0).1
    rw [show (w.run g' m' 0).m - (w.run g m 0).m = (↑(m'-m):ℂ) by
      simp [run,bare],Complex.norm_real,Real.norm_eq_abs] at hh
    exact hh
  have hmul : s.e^(1/2-ηB) * s.q = s.m := by
    unfold Stage.q Stage.m
    rw [← Real.rpow_add hep]
    congr 1
    ring
  by_contra! h
  have hpos : 0 < p 0 := by
    rw [hm] at h
    exact pos_of_mul_pos_left ((by positivity : 0 ≤ s.e^(1/2-ηB)*|g'-g|).trans_lt h)
      (Stage.m_pos hep).le
  have hnear : s.Near (p 0) (u 0) (v 0) := by
    constructor
    · change ‖(g':ℂ)-g‖ ≤ p 0*s.q
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hep (1/2-ηB))
      rw [mul_left_comm (s.e^(1/2-ηB)) (p 0),hmul,← hm]
      exact h.le
    · change s.RBall (p 0) ((0:Rem)-0)
      rw [sub_zero]
      exact s.zero_RBall _
  have hexp (k : ℕ) : 3^k*p 0 ≤ p k ∧ (w.stage g k).Near (p k) (u k) (v k) := by
    induction k with
    | zero => exact ⟨by simp,hnear⟩
    | succ k ih =>
      obtain ⟨h₁,_,h₂⟩ := Stage.cone (hr k) (ht k) (hu.quarter hr k) (hbox k)
        (hu k).1 (hv k).1 ih.2 (lt_of_lt_of_le (by positivity) ih.1)
      have hsuc : p (k+1) = |(w.stage g k).next.mass (w.step k (v k)) -
          (w.stage g k).next.mass (w.step k (u k))| := by
        unfold p u v
        rw [successor,run,run]
      rw [hsuc,successor,pow_succ',mul_assoc]
      exact ⟨(mul_le_mul_of_nonneg_left ih.1 (by norm_num)).trans h₁,h₂⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/2 / p 0) (by norm_num : (1:ℝ) < 3)
  exact ((div_lt_iff₀ hpos).mp hk).not_ge ((hexp k).1.trans (hb k))

end
end ConformalQFT.Lattice.Moving.System
