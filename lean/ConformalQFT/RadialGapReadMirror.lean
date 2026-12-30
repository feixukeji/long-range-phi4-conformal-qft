import ConformalQFT.RadialGapGasMirror
import ConformalQFT.RadialGapDensity

/-! The two differences can be taken on the exterior tests. This avoids
choosing any pullback of a Sobolev equivalence class on a polymer. -/
namespace ConformalQFT.Radial.Mark
open MeasureTheory Filter Topology ConformalPhi4 Finset
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Dynamics FSp
open Frame.MobileSource
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m C B : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
    {F : Dynamics.Frame A g m C B} {ν : Law} {i j : Fin 3} {k k' w w' : Data A}
    {R M T : ℝ} {r : ℕ} {f : ConformalQFT.Test}

theorem series_eq (hc : A.Critical g m) {u u' : Flow.E3 → ℝ} (hs : SourcePair i u u')
    (n l : ℕ) (hk : Matches i k k') (hw : Matches i w w') :
    series A g m n l u' k' w' = series A g m n l u k w := by
  have hz : SourcePair i 0 0 := fun _ => rfl
  unfold series
  refine congrArg₂ (· + ·) (Matches.separate hc _ (Matches.run hc hs _ _ hk)
    (Matches.run hc hz _ _ hw)) (sum_congr rfl fun a _ => ?_)
  exact Matches.terminal hc _ (Matches.run hc (hs.iterate _ _ _) _ _
    ((Matches.join hc (hs.iterate _ _ _) _ (Matches.run hc hs _ _ hk)
      (Matches.run hc hz _ _ hw)).relabel _))

theorem combined_eq (hc : A.Critical g m) {u u' : Flow.E3 → ℝ} (hs : SourcePair i u u')
    (n l : ℕ) (H : Sm) {W : Finset Blk} (hb : Mirror.mirror i W = W) (hk : Matches i k k') :
    Volume.combined A g m n l W (reflectSmooth i H) u' k' = Volume.combined A g m n l W H u k :=
  congrArg₂ (· + ·) (series_eq hc hs n l ((Matches.unit hc n hb).shift H) (hk.shift H))
    (Matches.terminal hc _ (Matches.run hc hs _ _ ((Matches.contact hc n hb hk).shift H)))

abbrev reflTest (i : Fin 3) := Point.pull (mirror i)

lemma reflect_twice (i : Fin 3) (x : R3) : mirror i (mirror i x) = x := by
  ext j
  change (if j = i then -(if j = i then -x j else x j) else
    (if j = i then -x j else x j)) = x j
  split <;> simp_all

lemma refl_comm (i j : Fin 3) (f : ConformalQFT.Test) :
    reflTest i (reflTest j f) = reflTest j (reflTest i f) := by
  ext x
  simp only [reflTest,Point.pull_apply]
  refine congrArg f ?_
  ext l
  change (if l = j then -(if l = i then -x l else x l) else (if l = i then -x l else x l)) =
    (if l = i then -(if l = j then -x l else x l) else (if l = j then -x l else x l))
  split_ifs <;> rfl

lemma source_mirror (i : Fin 3) (f : ConformalQFT.Test) :
    SourcePair i (f ∘ euclid) (reflTest i f ∘ euclid) :=
  fun x => congrArg f (reflect_twice i (euclid x))

lemma shift_mirror (A : D.Dynamics P ε) (i : Fin 3) (n : ℕ) (f : ConformalQFT.Test) :
    Initial.offset A n (reflTest i f) = reflectSmooth i (Initial.offset A n f) := by
  ext x
  rw [reflectSmooth_apply,Initial.offset,Initial.offset,Initial.H_shift,Initial.H_shift]
  conv_rhs => rw [← (mirror i).measurePreserving.integral_comp
    (mirror i).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change _ = D.P _ _ _ (mirror i (euclid x) - mirror i y) * f (mirror i y)
  rw [← map_sub,D.P_invariant]
  rfl

lemma bounded_mirror (hf : Initial.BoundedTest R M f) (i : Fin 3) :
    Initial.BoundedTest R M (reflTest i f) := by
  refine ⟨?_,hf.2.1,fun a ha x => ?_⟩
  · intro y hy
    have hu := hf.1 (tsupport_comp_subset_preimage f (mirror i).continuous hy)
    simpa only [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] using hu
  have he : Initial.raw (reflTest i f) = reflectSmooth i (Initial.raw f) := rfl
  rw [he,pa_reflectSmooth]
  change |(-1:ℝ) ^ a i * (pa a (Initial.raw f) : Flow.E3 → ℝ) (reflectE i x)| ≤ _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact hf.2.2 a ha _

lemma mass_mirror (i : Fin 3) (f : ConformalQFT.Test) :
    Volume.mass (reflTest i f ∘ euclid) = Volume.mass (f ∘ euclid) := by
  unfold Volume.mass
  nth_rw 1 [← (Mirror.preserves i).map_eq]
  refine (integral_map_equiv (μ := volume) (Mirror.equiv i)
    (fun x => |reflTest i f (euclid x)|)).trans ?_
  exact integral_congr_ae (ae_of_all _ fun x => congrArg abs (source_mirror i f x))

lemma box_mirror (i : Fin 3) (r : ℕ) :
    Mirror.mirror i (Initial.boxAt 0 r) = Initial.boxAt 0 r := by
  rw [center_box, blocks_mirror]

lemma den_mirror (hc : A.Critical g m) (i : Fin 3) (n l r : ℕ) (f : ConformalQFT.Test) :
    den A g m n l r 0 (reflTest i f) = den A g m n l r 0 f := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  rw [den,den,price_eq,price_eq,Initial.mobileSeed,Initial.mobileSeed,shift_mirror]
  exact congrArg Complex.re (Matches.terminal hc _ (Matches.run hc (source_mirror i f) _ _
    ((Matches.unit hc n (box_mirror i r)).shift _)))

lemma reading_mirror (d : Limit.PointCase F U ν) (hf : Initial.BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (n l : ℕ) (v : A.RealV) (hv : Mirror.Symmetric i v.val.val) :
    reading A g m n l r 0 (reflTest i f) v = reading A g m n l r 0 f v := by
  have he {u : ConformalQFT.Test} (hu : Initial.BoundedTest R M u) :=
    Limit.reading_formula d.ready.1 d.ready.2.1 d.ready.2.2.1 F.critical hu.compact
      ((show Initial.TestAt 0 R M u from hu).encloses hr) n l v
  rw [he (bounded_mirror hf i), he hf, den_mirror F.critical, shift_mirror,
    combined_eq F.critical (source_mirror i f) _ _ _ (box_mirror i r) hv]

def diff (j : Fin 3) (f : ConformalQFT.Test) (G : ConformalQFT.Test → ℝ) :=
  (G f - G (reflTest 0 f)) - (G (reflTest j f) - G (reflTest 0 (reflTest j f)))

def response (A : D.Dynamics P ε) (g m : ℝ) (n l r : ℕ) (v : A.RealV)
    (f : ConformalQFT.Test) := reading A g m n l r 0 f v

lemma diff_add (d : Limit.PointCase F U ν) (hf : Initial.BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (n l : ℕ) (v w : A.RealV) (c : ℝ) :
    diff j f (response A g m n l r (v+c • w)) =
      diff j f (response A g m n l r v) + c * diff j f (response A g m n l r w) := by
  have he {u : ConformalQFT.Test} (hu : Initial.BoundedTest R M u) :=
    d.lin hu.compact ((show Initial.TestAt 0 R M u from hu).encloses hr) n l v w c
  unfold diff response
  rw [he hf, he (bounded_mirror hf 0), he (bounded_mirror hf j),
    he (bounded_mirror (bounded_mirror hf j) 0)]
  ring

lemma diff_low (d : Limit.PointCase F U ν) (hf : Initial.BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (n l : ℕ) (v : A.RealV) (hv : v ∈ low A j) :
    diff j f (response A g m n l r v) = 0 := by
  let L := fun w => diff j f (response A g m n l r w)
  have he (x y : A.RealV) (c : ℝ) : L (x+c • y) = L x + c * L y := diff_add d hf hr n l x y c
  have ha (x y : A.RealV) : L (x+y) = L x + L y := by simpa only [one_smul,one_mul] using he x y 1
  have hz : L 0 = 0 := by
    have h := ha 0 0
    rw [zero_add] at h
    linarith
  change L v = 0
  unfold low at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    unfold L diff response
    rcases hv.2 with h|h
    · rw [reading_mirror d hf hr n l v h,reading_mirror d (bounded_mirror hf j) hr n l v h]
      ring
    rw [refl_comm 0 j, reading_mirror d hf hr n l v h,
      reading_mirror d (bounded_mirror hf 0) hr n l v h,sub_self]
  | zero => exact hz
  | add _ _ _ _ h₁ h₂ => rw [ha,h₁,h₂,zero_add]
  | smul c w _ hw =>
    have h := he 0 w c
    rw [zero_add,hz,hw,mul_zero,zero_add] at h
    exact h

theorem read_even (d : Limit.PointCase F U ν) (hf : Initial.BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (ht : Volume.mass (f ∘ euclid) ≤ T) (hj : j ≠ 0)
    (n k l : ℕ) (v : A.RealV) (hv : Parity A 1 v.val.val) :
    |diff j f (response A g m (n+k+1) l r (evolved F n v (k+1)))| ≤
      4 * (3 * charge D U C ε R M T r * (2*C * ((evenFactor P ε ^ k * A.combined v.val) / ε^2))) := by
  obtain ⟨u,hu,hs⟩ := even_last d hj n k hv
  let w := evolved F n v (k+1)
  have h := diff_add (j := j) d hf hr (n+k+1) l (w-u) u 1
  rw [one_smul, sub_add_cancel w u, diff_low d hf hr _ _ _ hu, zero_add, one_mul] at h
  rw [h,diff]
  have hb {p : ConformalQFT.Test} (hp : Initial.BoundedTest R M p)
      (hm : Volume.mass (p ∘ euclid) = Volume.mass (f ∘ euclid)) :=
    read_bound d hp hr (hm.trans_le ht) (n+k+1) l u hs
  unfold response
  exact (abs_sub ..).trans ((add_le_add
    ((abs_sub ..).trans (add_le_add (hb hf rfl) (hb (bounded_mirror hf 0) (mass_mirror ..))))
    ((abs_sub ..).trans (add_le_add (hb (bounded_mirror hf j) (mass_mirror ..))
      (hb (bounded_mirror (bounded_mirror hf j) 0)
        ((mass_mirror ..).trans (mass_mirror ..)))))).trans_eq (by ring))

end
end ConformalQFT.Radial.Mark
