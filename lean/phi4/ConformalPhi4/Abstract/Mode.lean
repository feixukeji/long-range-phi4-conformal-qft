import ConformalPhi4.Abstract.Basic
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

open Dichotomy

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a d h θ : ℝ} {T : ℕ → Module.End ℝ (ℝ × X)}

structure Gap (a d h θ : ℝ) : Prop where
  pos : 0 < a
  dn : 0 ≤ d
  hn : 0 ≤ h
  width : 0 < θ
  small : θ ≤ 1
  tiny : h ≤ θ * (a/4)
  fast : d ≤ a/8

def Safe (T : ℕ → Module.End ℝ (ℝ × X)) (v : ℝ × X) :=
  ∀ n, |(it T n v).1| ≤ ‖(it T n v).2‖

def later {Y : Type} (T : ℕ → Y) (n : ℕ) := fun k => T (n+k)

def ratio (T : ℕ → Module.End ℝ (ℝ × X)) (v : ℝ × X) (n : ℕ) :=
  (it T n v).1 / (it T n (e X)).1

lemma it_later (T : ℕ → Module.End ℝ (ℝ × X)) (k n : ℕ) (v : ℝ × X) :
    it (later T k) n (it T k v) = it T (k+n) v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [it,LinearMap.comp_apply,ih,later]; rfl

namespace OneStep
variable (t : OneStep T a d h) (p : Gap a d h θ)
include t
lemma shift (k : ℕ) : OneStep (later T k) a d h :=
  ⟨fun i => t.coeff (k+i),fun i => t.rest (k+i)⟩
include p

theorem cone (i : ℕ) (v : ℝ × X) {z : ℝ} (hz : θ ≤ z) (hz1 : z ≤ 1)
    (hv : ‖v.2‖ ≤ z * |v.1|) :
    a/2 * |v.1| ≤ |(T i v).1| ∧ ‖(T i v).2‖ ≤ z * |(T i v).1| := by
  have ha := p.pos
  have hn := p.dn
  have h0 := p.width.trans_le hz
  have h1 : |a*v.1| ≤ |a*v.1 - (T i v).1| + |(T i v).1| := by
    simpa using abs_add_le (a*v.1 - (T i v).1) (T i v).1
  rw [abs_mul,abs_of_pos ha,abs_sub_comm] at h1
  have h2 := hv.trans (mul_le_of_le_one_left (abs_nonneg _) hz1)
  have h3 : a/2 * |v.1| ≤ |(T i v).1| := by
    linarith [t.coeff i v, mul_le_mul_of_nonneg_left h2 ha.le,
      mul_nonneg ha.le (abs_nonneg v.1)]
  refine ⟨h3,(t.rest i v).trans ?_⟩
  have hh := p.tiny.trans (mul_le_mul_of_nonneg_right hz (div_nonneg ha.le (by norm_num : (0:ℝ) ≤ 4)))
  linarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg v.1),
    mul_le_mul (show d ≤ a/4 by linarith [p.fast]) hv (norm_nonneg _) (show 0 ≤ a/4 by positivity),
    mul_le_mul_of_nonneg_left h3 h0.le]

lemma dominant (n : ℕ) : (a/2)^n ≤ (it T n (e X)).1 ∧
    ‖(it T n (e X)).2‖ ≤ θ * (it T n (e X)).1 := by
  have ha := p.pos
  induction n with
  | zero => simp [it,e,p.width.le]
  | succ n ih =>
    let v := it T n (e X)
    have hp : 0 < v.1 := lt_of_lt_of_le (by positivity) ih.1
    have hs : ‖v.2‖ ≤ θ*v.1 := ih.2
    have hc := (abs_le.mp (t.coeff n v)).1
    have lo : a/2 * v.1 ≤ (T n v).1 := by
      have h1 := hs.trans (mul_le_of_le_one_left hp.le p.small)
      nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]
    have lo' : 0 < (T n v).1 := lt_of_lt_of_le (by positivity) lo
    refine ⟨?_,?_⟩
    · rw [pow_succ',show it T (n+1) (e X) = T n v from rfl]
      exact le_trans (mul_le_mul_of_nonneg_left ih.1 (by positivity)) lo
    · change ‖(T n v).2‖ ≤ θ*(T n v).1
      simpa only [abs_of_pos lo'] using
        (t.cone p n v le_rfl p.small (by rwa [abs_of_pos hp])).2

lemma den (n : ℕ) : 0 < (it T n (e X)).1 := by
  have := p.pos
  exact lt_of_lt_of_le (by positivity) (t.dominant p n).1

lemma backward (n : ℕ) (v : ℝ × X) (hv : (it T n v).1 = 0) (k : ℕ) (hk : k ≤ n) :
    |(it T k v).1| ≤ ‖(it T k v).2‖ := by
  by_contra! bad
  have aux (m : ℕ) : 0 < |(it T (k+m) v).1| ∧
      ‖(it T (k+m) v).2‖ ≤ |(it T (k+m) v).1| := by
    induction m with
    | zero => exact ⟨(norm_nonneg _).trans_lt bad,bad.le⟩
    | succ m ih =>
      have H := t.cone p (k+m) (it T (k+m) v) p.small le_rfl (by simpa using ih.2)
      exact ⟨lt_of_lt_of_le (mul_pos (half_pos p.pos) ih.1) H.1,by have q := H.2; rw [one_mul] at q; exact q⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [hv] using (aux m).1

theorem exists_safe (v : ℝ × X) : ∃ c : ℝ, Safe T (v - c • e X) := by
  have hb (n : ℕ) (k : ℕ) (hk : k ≤ n) :
      |(it T k (v - ratio T v n • e X)).1| ≤ ‖(it T k (v - ratio T v n • e X)).2‖ := by
    apply t.backward p n _ _ k hk
    simp only [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, ratio,
      div_mul_cancel₀ _ (t.den p n).ne',sub_self]
  have hc (n : ℕ) : ratio T v n ∈ Set.Icc (v.1 - ‖v.2‖) (v.1 + ‖v.2‖) := by
    have H := hb n 0 (Nat.zero_le n)
    simp [it,e,abs_le] at H
    constructor <;> linarith [H.1,H.2]
  obtain ⟨c, -, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq hc
  refine ⟨c,fun k => ?_⟩
  have he := ((continuous_line T v k).tendsto c).comp hl
  exact le_of_tendsto_of_tendsto he.fst_nhds.abs he.snd_nhds.norm
    (eventually_atTop.2 ⟨k,fun n hn => hb _ k (hn.trans hφ.le_apply)⟩)

lemma decay {v : ℝ × X} (hv : Safe T v) (n : ℕ) :
    ‖it T n v‖ ≤ (h+d)^n * ‖v.2‖ := by
  have eq (m : ℕ) : ‖it T m v‖ = ‖(it T m v).2‖ := by
    rw [Prod.norm_def,Real.norm_eq_abs,max_eq_right (hv m)]
  rw [eq]
  induction n with
  | zero => simp [it]
  | succ n ih =>
    have hhd := add_nonneg p.hn p.dn
    refine (t.rest n (it T n v)).trans ?_
    rw [pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hhd)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hv n) p.hn) le_rfl

lemma ratio_limit (v : ℝ × X) (c : ℝ) (hc : Safe T (v - c • e X)) :
    Tendsto (ratio T v) atTop (𝓝 c) := by
  have ha := p.pos
  have hh : h+d < a/2 := by
    nlinarith [p.fast,p.tiny,p.small]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (add_nonneg p.hn p.dn) (half_pos ha).le)
    ((div_lt_one (half_pos ha)).mpr hh)).mul_const ‖(v - c • e X).2‖
  rw [zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  have hd := t.den p n
  rw [Real.norm_eq_abs,ratio,div_sub' hd.ne',abs_div,abs_of_pos hd,div_pow,div_mul_eq_mul_div]
  have eq : (it T n v).1 - (it T n (e X)).1 * c = (it T n (v - c • e X)).1 := by
    simp [mul_comm]
  rw [eq]
  exact div_le_div₀ (mul_nonneg (pow_nonneg (add_nonneg p.hn p.dn) _) (norm_nonneg _))
    ((hc n).trans ((norm_snd_le _).trans (t.decay p hc n)))
    (by positivity) (t.dominant p n).1

def factor : (ℝ × X) →ₗ[ℝ] ℝ where
  toFun v := (t.exists_safe p v).choose
  map_add' x y := by
    have H (v : ℝ × X) := t.ratio_limit p v _ (t.exists_safe p v).choose_spec
    apply tendsto_nhds_unique (H (x+y))
    exact ((H x).add (H y)).congr' (Eventually.of_forall fun n => by simp [ratio,add_div])
  map_smul' c x := by
    have H (v : ℝ × X) := t.ratio_limit p v _ (t.exists_safe p v).choose_spec
    apply tendsto_nhds_unique (H (c • x))
    exact ((H x).const_mul c).congr' (Eventually.of_forall fun n => by simp [ratio,mul_div_assoc])

lemma safe (v : ℝ × X) : Safe T (v - t.factor p v • e X) :=
  (t.exists_safe p v).choose_spec

lemma bound (v : ℝ × X) : |v.1 - t.factor p v| ≤ ‖v.2‖ := by
  simpa [it,e] using t.safe p v 0

lemma factor_e : t.factor p (e X) = 1 := by
  have H := t.bound p (e X)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa [e] using H : |1 - t.factor p (e X)| ≤ 0))).symm

theorem decompose (v : ℝ × X) (n : ℕ) :
    ‖it T n v - t.factor p v • it T n (e X)‖ ≤ (h+d)^n * ‖v.2‖ := by
  simpa only [map_sub,map_smul,Prod.snd_sub,Prod.smul_snd,show (e X).2 = 0 from rfl,smul_zero,sub_zero] using t.decay p (t.safe p v) n


lemma factor_zero {v : ℝ × X} (hv : Safe T v) : t.factor p v = 0 :=
  tendsto_nhds_unique (t.ratio_limit p v _ (t.safe p v))
    (t.ratio_limit p v 0 (by simpa))

def lift : X →ₗ[ℝ] (ℝ × X) :=
  LinearMap.inr ℝ ℝ X - (t.factor p ∘ₗ LinearMap.inr ℝ ℝ X).smulRight (e X)

lemma lift_eq (x : X) : t.lift p x = (-t.factor p (0,x), x) := by
  ext <;> simp [lift,e]
lemma lift_norm (x : X) : ‖t.lift p x‖ = ‖x‖ := by
  rw [t.lift_eq p, Prod.norm_def, Real.norm_eq_abs,abs_neg,max_eq_right]
  simpa using t.bound p (0,x)
lemma lift_safe (x : X) : Safe T (t.lift p x) := t.safe p (0,x)

lemma lift_of_safe {v : ℝ × X} (hv : Safe T v) : t.lift p v.2 = v := by
  have H : t.factor p (0,v.2) = -v.1 := by
    rw [show ((0,v.2) : ℝ × X) = v - v.1 • e X by ext <;> simp [e],
      map_sub,map_smul,t.factor_e p,t.factor_zero p hv,smul_eq_mul,mul_one,zero_sub]
  rw [t.lift_eq p,H,neg_neg]

def mult (T : ℕ → Module.End ℝ (ℝ × X)) (n : ℕ) :=
  (it T (n+1) (e X)).1 / (it T n (e X)).1

def mode (T : ℕ → Module.End ℝ (ℝ × X)) (n : ℕ) :=
  (it T n (e X)).1⁻¹ • it T n (e X)

theorem multiplier (n : ℕ) :
    |mult T n - a| ≤ a/8 * θ ∧ a/2 ≤ mult T n ∧
    ‖mode T n - e X‖ ≤ θ := by
  let v := it T n (e X)
  have hv : 0 < v.1 := t.den p n
  have hs : ‖v.2‖ ≤ θ*v.1 := (t.dominant p n).2
  have ha := p.pos
  have h1 : |mult T n - a| ≤ a/8 * θ := by
    change |(T n v).1 / v.1 - a| ≤ _
    rw [div_sub' hv.ne',abs_div,abs_of_pos hv,div_le_iff₀ hv,mul_comm v.1 a,mul_assoc]
    exact (t.coeff n v).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  refine ⟨h1,by nlinarith [p.small,(abs_le.mp h1).1],?_⟩
  change ‖v.1⁻¹ • v - ((1,0) : ℝ × X)‖ ≤ θ
  rw [Prod.norm_def, max_le_iff,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,
    inv_mul_cancel₀ hv.ne',sub_self,norm_zero,Prod.snd_sub,sub_zero,Prod.smul_snd,
    norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hv,inv_mul_le_iff₀ hv,mul_comm]
  exact ⟨p.width.le,hs⟩

lemma product (n : ℕ) : ∏ i ∈ Finset.range n, mult T i = (it T n (e X)).1 := by
  induction n with
  | zero => simp [it,e]
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,mult,mul_div_cancel₀ _ (t.den p n).ne']

lemma column (n : ℕ) : (it T n (e X)).1 • mode T n = it T n (e X) := by
  rw [mode,smul_smul,mul_inv_cancel₀ (t.den p n).ne',one_smul]

theorem expansion (v : ℝ × X) (n : ℕ) :
    ‖it T n v - (t.factor p v * ∏ i ∈ Finset.range n, mult T i) • mode T n‖ ≤
      (h+d)^n * ‖v.2‖ := by
  rw [t.product p,mul_smul,t.column p]
  exact t.decompose p v n

end OneStep
end ConformalPhi4.Abstract
