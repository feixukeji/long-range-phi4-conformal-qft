import ConformalPhi4.UV.RealLength

/-! 固定正 a 时，只需非常粗的零阶界。先把该界和测试卷积公式
保留在闭集内，然后把分布按二进尺度分解。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap ENNReal
namespace ConformalPhi4.Flow.FC.UV
open DCutoff Limit Smear
open SchwartzSep (P)
open FieldBorel (KK)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def OrderZero (N : ℕ) (φ : Field R3) :=
  ∀ f : Test, ∀ C : ℝ, 0 ≤ C →
    (∀ x, |f x| ≤ C * (1 + ‖x‖)^(-(7:ℝ))) → |φ f| ≤ (N:ℝ)*C

def compatible (φ : Field R3) :=
  ∀ (i : ℕ) (u : Sm), Cs u → ∀ h : Cs (cvl (dyadic i) u),
    φ (sch _ h) = ∫ y, localAt i φ y * (u : E3 → ℝ) y

def goodFields (N : ℕ) := {φ : Field R3 | OrderZero N φ ∧ compatible φ}

lemma order_zero_kk {φ : Field R3} {N : ℕ} (h : OrderZero N φ) :
    φ ∈ FieldBorel.KK R3 7 (N*2^7) := by
  intro f
  have hp := apply_nonneg (P R3 7) f
  refine (h f (2^7 * P R3 7 f) (by positivity) ?_).trans_eq ?_
  · intro x
    simpa using WeakConv.P_decay 7 f x
  · push_cast; ring

lemma closed_order_zero (N : ℕ) : IsClosed {φ : Field R3 | OrderZero N φ} := by
  simp only [OrderZero,ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun C =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (FieldBorel.cont_ev f).abs continuous_const

lemma localAt_continuous (φ : Field R3) (i : ℕ) : Continuous (localAt i φ) :=
  (fv_cont (dTest i) φ).comp euclid.continuous

lemma countable_kk (n : ℕ) : FirstCountableTopology (FieldBorel.KK R3 7 n) := by
  obtain ⟨S,hS,hd⟩ := SchwartzSep.exists_dense (E := R3)
  have := hS.to_subtype
  let K := FieldBorel.KK R3 7 n
  let e := fun (φ : K) (f : S) => φ.val f.val
  have hc : Continuous e := continuous_pi fun _ => (FieldBorel.cont_ev _).comp continuous_subtype_val
  have he : Function.Injective e := by
    intro φ ψ h
    refine Subtype.ext (ContinuousLinearMap.ext fun f => sub_eq_zero.mp (abs_nonpos_iff.mp ?_))
    obtain ⟨m,N,hb⟩ := FieldBorel.exists_bd (φ.val-ψ.val)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨d,hd',ht⟩ := hd m f (ε/(N+1)) (by positivity)
    have h0 : (φ.val-ψ.val) d = 0 := sub_eq_zero.mpr (congrFun h ⟨d,hd'⟩)
    have H := hb (f-d)
    rw [map_sub,h0,sub_zero] at H
    rw [zero_add]
    exact H.trans ((mul_le_mul (le_add_of_nonneg_right zero_le_one) ht
      (apply_nonneg _ _) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))
  let : CompactSpace K := isCompact_iff_compactSpace.mp (WeakConv.KK_compact 7 n)
  exact (hc.isClosedEmbedding he).isEmbedding.firstCountableTopology

lemma localAt_integral_cont (i n : ℕ) {u : Sm} (hu : Cs u) :
    ContinuousOn (fun φ => ∫ y, localAt i φ y * (u : E3 → ℝ) y) (FieldBorel.KK R3 7 n) := by
  let A := (n:ℝ) * (2^7 * P R3 7 (dTest i))
  let b := fun y => A * (1 + ‖euclid y‖)^7 * |(u : E3 → ℝ) y|
  have hc : Continuous b :=
    (continuous_const.mul ((continuous_const.add euclid.continuous.norm).pow 7)).mul
      (sm_cont u).abs
  have hb : Integrable b := hc.integrable_of_hasCompactSupport hu.abs.mul_left
  let := countable_kk n
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated
    (F := fun φ : FieldBorel.KK R3 7 n => fun y => localAt i φ.val y * (u : E3 → ℝ) y)
    (fun φ => ((localAt_continuous φ.val i).mul (sm_cont u)).aestronglyMeasurable)
    (fun φ => ae_of_all _ fun y => ?_) hb
    (ae_of_all _ fun y => ((FieldBorel.cont_ev _).comp continuous_subtype_val).mul continuous_const)
  rw [Real.norm_eq_abs,abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact ((φ.property _).trans (mul_le_mul_of_nonneg_left
    (tr_bd 7 (euclid y) (dTest i)) (Nat.cast_nonneg _))).trans_eq (by unfold A; ring)

theorem compact_goodFields (N : ℕ) : IsCompact (goodFields N) := by
  let K := FieldBorel.KK R3 7 (N*2^7)
  have hs : goodFields N ⊆ K := fun _ h => order_zero_kk h.1
  refine (WeakConv.KK_compact 7 (N*2^7)).of_isClosed_subset ?_ hs
  rw [← closure_subset_iff_isClosed]
  intro φ hφ
  have hh : OrderZero N φ :=
    closure_minimal (fun _ h => h.1) (closed_order_zero N) hφ
  refine ⟨hh,fun i u hu h => ?_⟩
  have hne : NeBot (𝓝[goodFields N] φ) := mem_closure_iff_nhdsWithin_neBot.mp hφ
  refine tendsto_nhds_unique_of_eventuallyEq
    ((FieldBorel.cont_ev (sch _ h)).continuousWithinAt (s := goodFields N) (x := φ)).tendsto
    ((localAt_integral_cont i (N*2^7) hu φ (order_zero_kk hh)).mono hs).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with ψ hψ using hψ.2 i u hu h

lemma compatible_density {p : E3 → ℝ} (hp : Continuous p) {φ : Field R3}
    (hv : ∀ f : Test, φ f = ∫ x, p x * (raw f : E3 → ℝ) x) : compatible φ := by
  intro i u hu h
  let G := fun x y => p x * ((u : E3 → ℝ) y * (dyadic i : E3 → ℝ) (x-y))
  have hg : Continuous (Function.uncurry G) := (hp.comp continuous_fst).mul
    (((sm_cont u).comp continuous_snd).mul
      ((sm_cont (dyadic i)).comp (continuous_fst.sub continuous_snd)))
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    apply hg.integrable_of_hasCompactSupport
    let T : E3 × E3 → E3 × E3 := fun z => (z.1 + z.2,z.2)
    have ht : Continuous T := (continuous_fst.add continuous_snd).prodMk continuous_snd
    refine HasCompactSupport.intro (((dyadic_cs i).isCompact.prod hu.isCompact).image ht) ?_
    rintro ⟨x,y⟩ hne
    by_contra hz
    have hz' : (u : E3 → ℝ) y * (dyadic i : E3 → ℝ) (x-y) ≠ 0 := right_ne_zero_of_mul hz
    exact hne ⟨(x-y,y),⟨subset_tsupport _ (right_ne_zero_of_mul hz'),
      subset_tsupport _ (left_ne_zero_of_mul hz')⟩,Prod.ext (sub_add_cancel _ _) rfl⟩
  have he (x) : p x * (raw (sch _ h) : E3 → ℝ) x = ∫ y, G x y := by
    change p x * (cvl (dyadic i) u : E3 → ℝ) x = _
    rw [cvl_apply' (dyadic_cs i),← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => congrArg (p x * ·) (mul_comm _ _))
  rw [hv]
  simp_rw [he]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [localAt_eq hv,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun x => by unfold G; ring)

end
end ConformalPhi4.Flow.FC.UV
