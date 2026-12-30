import ConformalQFT.WightmanSmeared

/-! The unclipped inner products on the ordered Euclidean slice. We use
the reflected density, with real translation of the integration variables
so the two product tests are centered at zero. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1450000
variable {ν : Law} [IsProbabilityMeasure ν] {Δ : ℝ} {S : Moments}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {r L s K : ℝ} {f : Tests n} {g : Tests m}

def testProduct (f : Tests n) (x : Sites n) : ℝ := ∏ i, f i (x i)
def momentProduct (f : Tests n) (φ : Config) : ℂ := ∏ i, (φ (f i) : ℂ)
def placeAll (x : Sites n) (f : Tests n) : Tests n := fun i => placeTest (x i) (f i)

lemma crop_limit (hl : 0 < L) (x : Sites n) (f : Tests n) (φ : Config) :
    ∀ᶠ k in atTop, crop (level L k) x f φ = momentProduct (placeAll x f) φ := by
  have ht : Tendsto (level L) atTop atTop := by
    refine tendsto_atTop_mono (f := fun k : ℕ => L*k) ?_ (tendsto_natCast_atTop_atTop.const_mul_atTop hl)
    intro k
    unfold level
    linarith
  have hh : ∀ᶠ k in atTop, ∀ i, |valueAt x f φ i| ≤ level L k :=
    eventually_all.mpr fun i => ht.eventually (eventually_ge_atTop _)
  filter_upwards [hh] with k hk
  exact Finset.prod_congr rfl fun i _ =>
    congrArg Complex.ofReal (chopped_id (level_pos hl k) (hk i))

lemma crop_le {M : ℝ} (hp : 0 < M) (x : Sites n) (f : Tests n) (φ : Config) :
    ‖crop M x f φ‖ ≤ ‖momentProduct (placeAll x f) φ‖ := by
  rw [crop,momentProduct,norm_prod,norm_prod]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact chopped_le hp _

omit [IsProbabilityMeasure ν] in
lemma moment_mem (hc : HasPointwiseCorrelations ν S) (f : Tests n) :
    MemLp (momentProduct f) 2 ν := by
  have hm : Continuous (momentProduct f) :=
    continuous_finsetProd _ fun i _ => Complex.continuous_ofReal.comp (FieldBorel.cont_ev (f i))
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  simp only [momentProduct,← Complex.ofReal_prod,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simpa only [sq,Fin.prod_univ_add,Fin.append_left,Fin.append_right] using
    hc.integrable_moment (n+n) (Fin.append f f)

lemma crop_form_limit (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hl : 0 < L) (hk : 0 < K) (x : Sites n) (y : Sites m) (f : Tests n) (g : Tests m) :
    Tendsto (fun k => form ν timePlane.reflect (crop (level L k) x f) (crop (level K k) y g))
      atTop (𝓝 (form ν timePlane.reflect (momentProduct (placeAll x f))
        (momentProduct (placeAll y g)))) := by
  have hm := timePlane.preserves hi
  have h := ((moment_mem hc (placeAll x f)).comp_measurePreserving hm).norm.integrable_mul
    (moment_mem hc (placeAll y g)).norm
  unfold form
  refine tendsto_integral_of_dominated_convergence _
    (fun k => (((crop_mem ν (level L k) x f).comp_measurePreserving hm).star.integrable_mul
      (crop_mem ν (level K k) y g)).aestronglyMeasurable) h ?_ ?_
  · intro k
    refine ae_of_all _ fun φ => ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (crop_le (level_pos hl k) ..) (crop_le (level_pos hk k) ..)
      (norm_nonneg _) (norm_nonneg _)
  exact ae_of_all _ fun φ => tendsto_const_nhds.congr'
    (((crop_limit hl x f (timePlane.reflect φ)).and (crop_limit hk y g φ)).mono
      fun _ h => by simp only [h.1,h.2])

def gramAt (S : Moments) (x : Sites n) (y : Sites m) : ℂ :=
  S (n+m) (KernelRP.glue (x,y))

def smearedGram (S : Moments) (x : Sites n) (y : Sites m) (f : Tests n) (g : Tests m) :=
  ∫ a : Sites n × Sites m,
    (testProduct f a.1 : ℂ) * (testProduct g a.2 : ℂ) * gramAt S (a.1+x) (a.2+y)

omit [IsProbabilityMeasure ν] in
lemma form_density (hc : HasPointwiseCorrelations ν S)
    (x : Sites n) (y : Sites m) (f : Tests n) (g : Tests m)
    (hf : ∀ i, Inside timePlane.side (placeAll x f i))
    (hg : ∀ i, Inside timePlane.side (placeAll y g i)) :
    form ν timePlane.reflect (momentProduct (placeAll x f)) (momentProduct (placeAll y g)) =
      smearedGram S x y f g := by
  let F (i : Fin n) : KernelRP.SideTest := ⟨_,hf i⟩
  let G (i : Fin m) : KernelRP.SideTest := ⟨_,hg i⟩
  have hm (p : ℕ) (a : Fin p → KernelRP.SideTest) :
      KernelRP.monomial a = momentProduct (fun i => (a i).val) := by
    funext φ
    simp [KernelRP.monomial,momentProduct]
  have he := (KernelRP.monomial_pair hc F G).2
  have : Measure.IsAddHaarMeasure (volume : Measure (Sites n × Sites m)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Sites n)) (volume : Measure (Sites m))
  rw [hm,hm,← integral_add_right_eq_self _ (x,y)] at he
  refine he.trans ?_
  unfold smearedGram
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [KernelRP.integrand,KernelRP.ctensor,KernelRP.tensor,F,G,placeAll,
    place_apply,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_sub_cancel_right,
    Complex.conj_ofReal,testProduct,gramAt]
  rfl

lemma exp_exists (ν : Law) (L : ℝ) (f : Tests n) : ∃ J > (0:ℝ), Exponential ν L J f := by
  let a (i : Fin n) := ∫ φ, Real.exp (|φ (f i)| / L) ∂ν
  have ha (i) : 0 ≤ a i := integral_nonneg fun _ => (Real.exp_pos _).le
  exact ⟨1+∑ i, a i,add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => ha i),
    fun i => (Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)⟩

lemma unclipped_gram (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hv : RealizesWords ν V)
    (hr : 0 < r) (hl : 0 < L) (hf : Localized r f) (hs : 0 < s) (hk : 0 < K) (hg : Localized s g)
    {x : Sites n} (hx : positiveTimes x) {y : Sites m} (hy : positiveTimes y) :
    ⟪unclipped V r L f (wick ∘ x),unclipped V s K g (wick ∘ y)⟫_ℂ =
      smearedGram S (locations r x) (locations s y) f g := by
  obtain ⟨J,hJ,hf'⟩ := exp_exists ν L f
  obtain ⟨J',hJ',hg'⟩ := exp_exists ν K g
  have hmem {k : ℕ} {x : Sites k} (hx : positiveTimes x) : wick ∘ x ∈ gaps k := by
    intro i
    rw [upper_iff]
    simpa [spatial,wick] using hx i
  have h := (truncation_limit hi hc he hv hl hJ hf' hr hf (hmem hx)).inner (𝕜 := ℂ)
    (truncation_limit hi hc he hv hk hJ' hg' hs hg (hmem hy))
  simp_rw [truncated_inner_real hi hc hv hr hf hx hs hg hy] at h
  refine (tendsto_nhds_unique h (crop_form_limit hi hc hl hk _ _ _ _)).trans ?_
  exact form_density hc _ _ _ _
    (fun i => support_locations hr hf hx _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    (fun i => support_locations hs hg hy _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

end
end ConformalQFT.Spacetime.Wick
