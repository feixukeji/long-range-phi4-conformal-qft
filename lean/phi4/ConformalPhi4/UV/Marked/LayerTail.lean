import ConformalPhi4.UV.Marked.Distance

/-! 将单层误差传到任意更深的同一个终点。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open private inside_layer from ConformalPhi4.UV.Marked.Roll
variable {s : SD} (v : VB s) {u : Sm} {j i n : ℕ}

lemma layer_diff (hj : i < j) (h : seen s j u) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2)
    (k : ℕ) (hk : i+1 ≤ k) (φ : Sm) :
    |total v j u (offset v (i+1) u) 1 k φ - total v j u (offset v i u) 1 k φ| ≤ b *
      (total v j u (offset v i u) 2 k φ + (total v j u (singleShift v i u) b⁻¹ k φ +
        total v j u (singleShift v i u) (-b⁻¹) k φ)) := by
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
    have hm := tilt_distance (prefix_tilt v hj.le h)
      (hi.tilt h.1 h.2 (single_eval v h.1 i)) (prefix_tilt v (show i+1 ≤ j from hj) h)
      he h.1 (F := fun ζ => Real.exp (action v j (ζ+φ)))
      (((action_meas v j).comp (measurable_id.add_const φ)).exp)
      (fun _ => action_bound v j _) (fun _ => (Real.exp_pos _).le) hb hb'
    simpa only [read,total,partition,add_assoc] using hm
  | succ k hk ih =>
    simp only [total_step v j k]
    have hj₁ := total_int v j k u (singleShift v i u) b⁻¹ φ
    have hj₂ := total_int v j k u (singleShift v i u) (-b⁻¹) φ
    have ht := total_int v j k u (offset v i u) 2 φ
    erw [← integral_sub (total_int v j k _ _ _ _) (total_int v j k _ _ _ _),
      ← integral_add hj₁ hj₂,← integral_add ht (hj₁.add hj₂),← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono
      ((total_int ..).sub (total_int ..)).abs ((ht.add (hj₁.add hj₂)).const_mul b)
      fun _ => ih _)

lemma interpolate (h : seen s j u) (hi : i ≤ j) {a t : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (k : ℕ) (hk : i ≤ k) (φ : Sm) :
    total v j u (offset v i u) (a*t) k φ ≤ a * total v j u (offset v i u) t k φ +
      (1-a) * total v j u (offset v i u) 0 k φ := by
  induction k, hk using Nat.le_induction generalizing φ with
  | base =>
    let F := fun ζ => Real.exp (action v j (ζ+φ))
    have hm : Measurable F := ((action_meas v j).comp (measurable_id.add_const φ)).exp
    have hb (ζ) : |F ζ| ≤ cost v j := action_bound v j _
    have hx := prefix_tilt v hi h
    have he (q : ℝ) : total v j u (offset v i u) q i φ =
        ∫ ζ, Real.exp (q*ell u ζ) * F ζ ∂roll v j i := by
      rw [total,partition,(hx q).2 F hm]
      simp only [F,add_assoc]
    rw [he,he,he,← integral_const_mul,← integral_const_mul,
      ← integral_add ((tilt_int hx _ hm hb).const_mul a) ((tilt_int hx _ hm hb).const_mul (1-a))]
    refine integral_mono (tilt_int hx _ hm hb) (((tilt_int hx _ hm hb).const_mul a).add
      ((tilt_int hx _ hm hb).const_mul _)) (fun ζ => ?_)
    have hh := convexOn_exp.2 (Set.mem_univ (t*ell u ζ)) (Set.mem_univ 0)
      ha (sub_nonneg.mpr ha') (show a+(1-a)=1 by ring)
    simpa only [smul_eq_mul,mul_zero,add_zero,zero_mul,add_mul,mul_assoc] using
      (mul_le_mul_of_nonneg_right hh (show 0 ≤ F ζ from (Real.exp_pos _).le))
  | succ k hk ih =>
    rw [total_step,total_step,total_step,← integral_const_mul,← integral_const_mul,
      ← integral_add ((total_int v j k _ _ _ _).const_mul a) ((total_int v j k _ _ _ _).const_mul (1-a))]
    exact integral_mono (total_int ..) (((total_int ..).const_mul a).add
      ((total_int ..).const_mul _)) fun _ => ih _

theorem prefix_two (h : seen s j u) {l : ℕ} (hl : l ≤ j) {B : ℝ}
    (hb : total v j u (offset v n u) 4 l 0 ≤ B)
    (hs : ∀ d, n+d < l → total v j u (singleShift v (n+d) u) (2*(toll d)⁻¹) l 0 ≤ B)
    (h₀ : v.B.Zi (boxes s.L j) v.B.V l 0 ≤ B) (k : ℕ) (hk : n+k ≤ l) :
    total v j u (offset v (n+k) u) 2 l 0 ≤ B := by
  have hi (d : ℕ) (hd : n+d ≤ l) : total v j u (offset v (n+d) u) (2*(share d)⁻¹) l 0 ≤ B := by
    induction d with
    | zero => rw [show (share 0)⁻¹ = 2 by norm_num [share],show (2:ℝ)*2=4 by norm_num]; exact hb
    | succ d ih =>
      have hp := share_pos d
      have hq := toll_pos d
      have ht := share_pos (d+1)
      have he : share d + toll d = share (d+1) := by
        unfold share toll; rw [pow_succ _ (d+1)]; ring
      have hw : share d/share (d+1) + toll d/share (d+1) = 1 := by
        rw [← add_div,he,div_self ht.ne']
      have hu := mix v (show n+d < j by omega) h (div_nonneg hp.le ht.le)
        (div_nonneg hq.le ht.le) hw (p := 2*(share d)⁻¹) (q := 2*(toll d)⁻¹)
        (t := 2*(share (d+1))⁻¹) (by field_simp) (by field_simp) l hd 0
      exact hu.trans ((add_le_add (mul_le_mul_of_nonneg_left (ih (by omega))
        (div_nonneg hp.le ht.le)) (mul_le_mul_of_nonneg_left (hs d (by omega))
        (div_nonneg hq.le ht.le))).trans_eq (by rw [← add_mul,hw,one_mul]))
  have hp := share_pos k
  have ha : share k ≤ 1 := sub_le_self _ (by positivity)
  have ht := interpolate v h (hk.trans hl) hp.le ha (t := 2*(share k)⁻¹) l hk 0
  rw [show share k * (2*(share k)⁻¹) = 2 by field_simp] at ht
  have hz : total v j u (offset v (n+k) u) 0 l 0 ≤ B := by
    simpa [total,gain] using h₀
  exact ht.trans ((add_le_add (mul_le_mul_of_nonneg_left (hi k hk) hp.le)
    (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ha))).trans_eq (by ring))

end
end ConformalPhi4.Flow.FC.UV.Marked
