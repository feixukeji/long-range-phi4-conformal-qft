import ConformalPhi4.UV.Marked.ConvexTilt

/-! 层 i+1 的实源矩受两项控制。前 i 层合并移位和第 i 层
单独移位都放入同一个最终的配分函数。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open private inside_layer from ConformalPhi4.UV.Marked.Roll
variable {s : SD} (v : VB s) {u : Sm} {j i n : ℕ}

def singleBand (v : VB s) (i : ℕ) : Sm :=
  let a := (s.L:ℝ)^i
  scl ((a^(-s.D.Δ))^2) (-a⁻¹) (noiseGammaSmooth s.D v.P s.odd s.large i)

def singleShift (v : VB s) (i : ℕ) (u : Sm) := cvl u (singleBand v i)

lemma single_eval (hu : Cs u) (i : ℕ) (x : E3) :
    (singleShift v i u : E3 → ℝ) x =
      ∫ y, (u:E3 → ℝ) y * layerValue s.D s.L i (y-x) := by
  rw [singleShift,cvl_apply hu]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [singleBand,scl_apply,layerValue]
  rw [neg_smul,← smul_neg,neg_sub]; rfl

def total (j : ℕ) (u x : Sm) (t : ℝ) (k : ℕ) (φ : Sm) :=
  gain u x t * v.B.Zi (boxes s.L j) v.B.V k (t • x + φ)

lemma zi_meas (j k : ℕ) :
    Measurable (v.B.Zi (boxes s.L j) v.B.V k) := by
  rw [funext (partition v j k)]
  have hh : Measurable (fun p : Sm × Sm => Real.exp (action v j (p.2+p.1))) :=
    ((action_meas v j).comp (measurable_snd.add measurable_fst)).exp
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := roll v j k)).measurable

lemma zi_bounded (j k : ℕ) (φ : Sm) :
    |v.B.Zi (boxes s.L j) v.B.V k φ| ≤ cost v j := by
  rw [partition,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const (cost v j))
    (ae_of_all _ fun _ => action_bound v j _)).trans (by simp)

lemma total_int (j k : ℕ) (u x : Sm) (t : ℝ) (φ : Sm) :
    Integrable (fun ω => total v j u x t k (noise v j k ω+φ)) (v.B.N k).P := by
  have hm : Measurable fun ω => t • x + (noise v j k ω+φ) :=
    measurable_const.add (((v.B.N k).fs_meas _).add_const _)
  exact (Integrable.of_bound ((zi_meas v j k).comp hm).aestronglyMeasurable
    (cost v j) (ae_of_all _ fun _ => zi_bounded v j k _)).const_mul _

lemma total_step (j k : ℕ) (u x : Sm) (t : ℝ) (φ : Sm) :
    total v j u x t (k+1) φ =
      ∫ ω, total v j u x t k (noise v j k ω+φ) ∂(v.B.N k).P := by
  rw [total,Bulk.Zi]
  simp only [total,integral_const_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ => congrArg _ (add_left_comm ..))

def seen (s : SD) (j : ℕ) (u : Sm) := Cs u ∧
  ∀ x : E3, (s.L:ℝ)^(j-1) < ‖x‖ → (u:E3 → ℝ) x = 0

lemma prefix_tilt (hj : i ≤ j) (h : seen s j u) : Tilt (roll v j i) u (offset v i u) :=
  (roll_inside v hj).tilt h.1 h.2 (offset_eval _ _ h.1)

lemma mix (hj : i < j) (h : seen s j u) {a b p q t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (hp : a*p=t) (hq : b*q=t)
    (k : ℕ) (hk : i+1 ≤ k) (φ : Sm) :
    total v j u (offset v (i+1) u) t k φ ≤
      a * total v j u (offset v i u) p k φ +
      b * total v j u (singleShift v i u) q k φ := by
  induction k, hk using Nat.le_induction generalizing φ with
  | base =>
    let N := v.B.N i
    let A := v.B.cells (boxes s.L j) i
    let μ := N.P.map (N.fs A)
    have hi : Inside μ (layerValue s.D s.L i) ((s.L:ℝ)^(j-1)) :=
      inside_layer s.D v.P s.odd s.large N (congrFun v.hN i) A
        (j := j) (fun _ hx => center_cells v.B s.odd s.large hj hx)
    have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (N.fs_meas A).aemeasurable
    have he : roll v j (i+1) = (μ.prod (roll v j i)).map (fun p => p.2+p.1) := by
      have hu := Measure.map_prod_map N.P (roll v j i) (N.fs_meas A) measurable_id
      rw [Measure.map_id] at hu
      unfold μ
      rw [hu,Measure.map_map (show Measurable (fun p : Sm × Sm => p.2+p.1)
        from measurable_snd.add measurable_fst) ((N.fs_meas A).prodMap measurable_id)]
      rfl
    have hm := tilt_mix (prefix_tilt v hj.le h)
      (hi.tilt h.1 h.2 (single_eval v h.1 i)) (prefix_tilt v (show i+1 ≤ j from hj) h)
      he h.1 (F := fun ζ => Real.exp (action v j (ζ+φ)))
      (((action_meas v j).comp (measurable_id.add_const φ)).exp)
      (fun _ => action_bound v j _) (fun _ => (Real.exp_pos _).le) ha hb hab hp hq
    simpa only [total,partition,add_assoc] using hm
  | succ k hk ih =>
    rw [total_step,total_step,total_step,← integral_const_mul,← integral_const_mul,
      ← integral_add ((total_int v j k _ _ _ _).const_mul a) ((total_int v j k _ _ _ _).const_mul b)]
    exact integral_mono (total_int ..) (((total_int ..).const_mul a).add
      ((total_int ..).const_mul b)) fun _ => ih _

def share (d : ℕ) := 1-(1/2:ℝ)^(d+1)
def toll (d : ℕ) := (1/2:ℝ)^(d+2)

lemma share_pos (d : ℕ) : 0 < share d :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
lemma toll_pos (d : ℕ) : 0 < toll d := by unfold toll; positivity

theorem combine (h : seen s j u) (hn : n ≤ j) {B : ℝ}
    (hb : total v j u (offset v n u) 2 j 0 ≤ B)
    (hs : ∀ d, n+d < j → total v j u (singleShift v (n+d) u) (toll d)⁻¹ j 0 ≤ B)
    (h₀ : v.B.Zi (boxes s.L j) v.B.V j 0 ≤ B) :
    total v j u (offset v j u) 1 j 0 ≤ B := by
  have hi (d : ℕ) (hd : n+d ≤ j) : total v j u (offset v (n+d) u) (share d)⁻¹ j 0 ≤ B := by
    induction d with
    | zero => rw [show (share 0)⁻¹ = 2 by norm_num [share]]; exact hb
    | succ d ih =>
      have hp := share_pos d
      have hq := toll_pos d
      have ht := share_pos (d+1)
      have he : share d + toll d = share (d+1) := by
        unfold share toll; rw [pow_succ _ (d+1)]; ring
      have hw : share d/share (d+1) + toll d/share (d+1) = 1 := by
        rw [← add_div,he,div_self ht.ne']
      have hu := mix v (show n+d < j by omega) h (div_nonneg hp.le ht.le)
        (div_nonneg hq.le ht.le) hw (p := (share d)⁻¹) (q := (toll d)⁻¹)
        (t := (share (d+1))⁻¹) (by field_simp) (by field_simp) j hd 0
      exact hu.trans ((add_le_add (mul_le_mul_of_nonneg_left (ih (by omega))
        (div_nonneg hp.le ht.le)) (mul_le_mul_of_nonneg_left (hs d (by omega))
        (div_nonneg hq.le ht.le))).trans_eq (by rw [← add_mul,hw,one_mul]))
  let a := share (j-n)
  have ha : 0 < a := share_pos _
  have ht : 0 ≤ 1-a := sub_nonneg.mpr (sub_le_self _ (by positivity))
  have hu := hi (j-n) (by omega)
  rw [Nat.add_sub_of_le hn] at hu
  let F := fun ζ => Real.exp (action v j ζ)
  let X := fun ζ => ell u ζ
  let M := roll v j j
  have hm : Measurable F := (action_meas v j).exp
  have hb' (ζ) : |F ζ| ≤ cost v j := action_bound v j _
  have hI := prefix_tilt v le_rfl h
  have he (t : ℝ) : total v j u (offset v j u) t j 0 =
      ∫ ζ, Real.exp (t * X ζ) * F ζ ∂M := by
    rw [total,add_zero,partition]
    exact ((hI t).2 F hm).symm
  have hv : Integrable F M := Integrable.of_bound hm.aestronglyMeasurable _
    (ae_of_all _ hb')
  rw [he] at hu ⊢
  rw [partition] at h₀
  simp only [add_zero] at h₀
  refine le_trans (b := a * (∫ ζ, Real.exp (a⁻¹ * X ζ) * F ζ ∂M) +
    (1-a) * ∫ ζ, F ζ ∂M) ?_ ?_
  · rw [← integral_const_mul,← integral_const_mul,
      ← integral_add ((tilt_int hI _ hm hb').const_mul a) (hv.const_mul _)]
    refine integral_mono (tilt_int hI _ hm hb') (((tilt_int hI _ hm hb').const_mul a).add
      (hv.const_mul _)) (fun ζ => ?_)
    have hh := convexOn_exp.2 (Set.mem_univ (a⁻¹*X ζ)) (Set.mem_univ 0)
      ha.le ht (show a+(1-a)=1 by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one,mul_inv_cancel_left₀ ha.ne'] at hh
    simpa only [one_mul,add_mul,mul_assoc] using
      (mul_le_mul_of_nonneg_right hh (show 0 ≤ F ζ from (Real.exp_pos _).le))
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha.le)
    (mul_le_mul_of_nonneg_left h₀ ht)).trans_eq (by unfold a; ring)

end
end ConformalPhi4.Flow.FC.UV.Marked
