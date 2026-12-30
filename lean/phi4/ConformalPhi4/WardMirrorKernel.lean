import ConformalPhi4.WardMirrorFields

/-! Action of a coordinate reflection on the local potential and on Q.
The half-open cube boundary is discarded only in almost-everywhere identities. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Mirror
noncomputable section
open Flow Flow.FC Tiling Cluster Polymer Reblock Extraction Step Classical
set_option maxHeartbeats 700000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {i : Fin 3}
open MeasureTheory.Measure

def Correspond (i : Fin 3) (X : Finset Blk) (z : E3) : Prop :=
  ∀ x ∈ X, z ∈ cb (reflectBlock i x) ↔ reflectE i z ∈ cb x

lemma cb_ae (i : Fin 3) (x : Blk) :
    ∀ᵐ z ∂(volume : Measure E3), z ∈ cb (reflectBlock i x) ↔ reflectE i z ∈ cb x := by
  have hu (l : Blk) : ∀ᵐ r ∂(volume : Measure E3), r ∈ cb l → reflectE i r ∈ cb (reflectBlock i l) :=
    (ae_restrict_iff' (cb_meas l)).mp ((preserves_cb i _ _ (twice i l).symm).quasiMeasurePreserving.ae
      (ae_restrict_mem (cb_meas _)))
  filter_upwards [hu (reflectBlock i x),(preserves i).quasiMeasurePreserving.ae (hu x)] with r hr hr'
  simpa only [twice,invol] using Iff.intro (by simpa only [twice] using hr :
    r ∈ cb (reflectBlock i x) → reflectE i r ∈ cb x)
    (by simpa only [invol] using hr' : reflectE i r ∈ cb x → r ∈ cb (reflectBlock i x))

lemma correspond_ae (i : Fin 3) (X : Finset Blk) :
    ∀ᵐ z ∂(volume : Measure E3), Correspond i X z := by
  have h : ∀ᵐ z ∂(volume : Measure E3), ∀ l : X, z ∈ cb (reflectBlock i l.val) ↔ reflectE i z ∈ cb l.val :=
    ae_all_iff.mpr fun l => cb_ae i l.val
  exact h.mono fun _ h x hx => h ⟨_,hx⟩

lemma pair_iff {z r : E3} (hz : Correspond i X z) (hr : Correspond i X r) :
    (z,r) ∈ tX (mirror i X) ↔ (reflectE i z,reflectE i r) ∈ tX X := by
  simp only [tX,Set.mem_ofPred_eq,mirror,exists_mem_image,forall_mem_image,(inj i).eq_iff]
  refine exists_congr fun a => and_congr_right fun ha =>
    exists_congr fun b => and_congr_right fun hb => ?_
  rw [hz a ha,hr b hb]

def pair (i : Fin 3) := (equiv i).prodCongr (equiv i)

theorem pair_mp (i : Fin 3) (X : Finset Blk) :
    MeasurePreserving (pair i) (volume.restrict (tX (mirror i X))) (volume.restrict (tX X)) := by
  have hp : MeasurePreserving (pair i) volume volume := by
    rw [volume_eq_prod]
    exact (preserves i).prod (preserves i)
  have he : tX (mirror i X) =ᵐ[volume] pair i ⁻¹' tX X := by
    rw [volume_eq_prod]
    filter_upwards [quasiMeasurePreserving_fst.ae (correspond_ae i X),
      quasiMeasurePreserving_snd.ae (correspond_ae i X)] with z hz hr
    exact propext (pair_iff hz hr)
  rw [Measure.restrict_congr_set he]
  exact hp.restrict_preimage (tX_meas _)

variable {φ : Field σ hσ X} {ψ : Field σ hσ (mirror i X)}

lemma sum_mirror {R : Type*} [AddCommMonoid R]
    (f : (mirror i X) → R) (g : X → R)
    (h : ∀ x : X, f ⟨_,mem_image_of_mem (reflectBlock i) x.property⟩ = g x) :
    ∑ y, f y = ∑ x, g x := by
  symm
  refine sum_bij (fun x _ => ⟨_,mem_image_of_mem (reflectBlock i) x.property⟩)
    (fun _ _ => mem_univ _) ?_ ?_ (fun x _ => (h x).symm)
  · exact fun _ _ _ _ he => Subtype.ext (inj i (congrArg Subtype.val he))
  · intro y _
    obtain ⟨x,hx,hxy⟩ := mem_image.mp y.property
    exact ⟨⟨x,hx⟩,mem_univ _,Subtype.ext hxy⟩

theorem Rel.value (h : Rel i φ ψ) :
    fieldValue ψ =ᵐ[volume] (fun z => fieldValue φ (reflectE i z)) := by
  have ht : ∀ᵐ z ∂(volume : Measure E3), ∀ x : X, z ∈ cb (reflectBlock i x.val) →
      fieldTrace ψ ⟨_,mem_image_of_mem (reflectBlock i) x.property⟩ (zeroIndex 2) z =
        fieldTrace φ x (zeroIndex 2) (reflectE i z) := by
    refine ae_all_iff.mpr fun x => (ae_restrict_iff' (cb_meas _)).mp ?_
    simpa only [Filter.EventuallyEq,zeroIndex,Pi.zero_apply,pow_zero,one_mul] using
      h.trace x ⟨_,mem_image_of_mem _ x.property⟩ rfl (zeroIndex 2)
  filter_upwards [ht,correspond_ae i X] with z hz hc
  refine sum_mirror _ _ fun x => ?_
  by_cases hm : z ∈ cb (reflectBlock i x.val)
  · exact (Set.indicator_of_mem hm _).trans ((hz x hm).trans
      (Set.indicator_of_mem ((hc _ x.property).mp hm) _).symm)
  · rw [Set.indicator_of_notMem hm,Set.indicator_of_notMem (mt (hc _ x.property).mpr hm)]

theorem Rel.potential_eq (h : Rel i φ ψ) (g m : ℂ) (c : ℝ) :
    potential Set.univ g m c ψ = potential Set.univ g m c φ := by
  unfold potential
  simp only [Set.univ_inter]
  refine sum_mirror _ _ fun x => ?_
  rw [integral_cb i x.val (reflectBlock i x.val) rfl]
  apply integral_congr_ae
  filter_upwards [h.trace x ⟨_,mem_image_of_mem _ x.property⟩ rfl (zeroIndex 2)] with z hz
  simp only [zeroIndex,Pi.zero_apply,pow_zero,one_mul] at hz
  simp only [zeroIndex,hz]

lemma reflected_kernel (w : WeightedKernels) (i : Fin 3) (p : Fin 3) :
    ∀ᵐ z ∂(volume : Measure (E3 × E3)),
      w.rep p (WithLp.toLp 2 (reflectE i z.1 - reflectE i z.2)) =
        w.rep p (WithLp.toLp 2 (z.1-z.2)) := by
  have hd : QuasiMeasurePreserving (fun z : E3 × E3 => z.1 - z.2)
      (volume : Measure (E3 × E3)) volume := by
    rw [Measure.volume_eq_prod]
    exact quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  have he := (PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hd
  filter_upwards [he.ae_eq (w.rep_reflect i p)] with z hz
  rw [← sub i]; exact hz

theorem Rel.localQ_eq (h : Rel i φ ψ) {K₁ ε : ℝ} (D : CovarianceData K₁ σ L ε)
    (g : ℂ) (w : WeightedKernels) (j : ℕ) :
    localQ L j g (D.C : E3 → ℝ) w ψ = localQ L j g (D.C : E3 → ℝ) w φ := by
  simp only [localQ,poly]
  split_ifs
  swap
  · rfl
  congr 1
  rw [← (pair_mp i X).map_eq,integral_map_equiv]
  apply integral_congr_ae
  have hf : ∀ᵐ z ∂(volume : Measure (E3 × E3)), fieldValue ψ z.1 =
      fieldValue φ (reflectE i z.1) := by
    rw [volume_eq_prod]; exact quasiMeasurePreserving_fst.ae_eq h.value
  have hs : ∀ᵐ z ∂(volume : Measure (E3 × E3)), fieldValue ψ z.2 =
      fieldValue φ (reflectE i z.2) := by
    rw [volume_eq_prod]; exact quasiMeasurePreserving_snd.ae_eq h.value
  filter_upwards [ae_restrict_of_ae hf,ae_restrict_of_ae hs,
    ae_restrict_of_ae (reflected_kernel w i 0),ae_restrict_of_ae (reflected_kernel w i 1),
    ae_restrict_of_ae (reflected_kernel w i 2)] with z h₁ h₂ h₃ h₄ h₅
  have he : (D.C:E3 → ℝ) (reflectE i z.1-reflectE i z.2) = (D.C:E3 → ℝ) (z.1-z.2) := by
    rw [← sub,D.reflection_C]
  simp only [show pair i z = (reflectE i z.1,reflectE i z.2) from rfl,h₁,h₂,h₃,h₄,h₅,he]

end
end ConformalPhi4.BMS.Mirror
