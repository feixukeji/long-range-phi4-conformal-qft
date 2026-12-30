import ConformalPhi4.Volume.GasJetHyp

/-! Terminal jets in the actual periodic background. -/
open Filter Finset MeasureTheory
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Jet Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {f : Sm}

def torusV (a : ℕ) (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (f : Sm) (i : Site a) :=
  vPath A g m n f (block 0 (rep i))

def torusPath (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (f : Sm) (X : Finset (Site a)) (t : ℝ) := (torusK A g m n a X (t • f)).re

def terminalPath (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (f : Sm) (X : Finset (Site a)) (t : ℝ) :=
  ratio (siteWeight a A g m n (t • f)) (fun Y => torusK A g m n a Y (t • f)) X

omit [NeZero P.L] in
theorem siteWeight_line (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (hf : f ∈ periodicSet a)
    (i : Site a) (t : ℝ) :
    siteWeight a A g m n (t • f) i = (Real.exp (-torusV a A g m n f i t) : ℂ) := by
  have ht : t • f ∈ periodicSet a := fun x z => congrArg (t * ·) (hf x z)
  let l := block 0 (rep i)
  have he := bare_potential A.S.rg.hσ (NeZero.pos a) ht
    (quartic A g m n) (massTerm A g m n) (A.J.D.cov.C 0) l
  rw [potential_wc,show reduce a l.pos = i from reduce_rep i,
    ← Complex.ofReal_neg,← Complex.ofReal_exp] at he
  unfold siteWeight
  rw [← wick_eq A]; exact he

theorem terminalPath_eq (hc : A.Critical g m) (n : ℕ) (hf : f ∈ periodicSet a)
    (X : Finset (Site a)) :
    terminalPath a A g m n f X =
    lineRatio Adj univ (torusV a A g m n f) (torusPath a A g m n f) X := by
  funext t
  have he : (fun Y => (torusPath a A g m n f Y t : ℂ)) = fun Y => torusK A g m n a Y (t • f) :=
    funext fun Y => Complex.conj_eq_iff_re.mp (torusK_real hc n Y _)
  have hv := funext fun i => siteWeight_line A g m n hf i t
  rw [terminalPath,lineRatio,endRatio,outside_empty,ratio,Z,hv,← he]
  simp only [outsideGas,Ins.gOut,Extraction.gasOn,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_prod]

variable (room : JetRoom A) (hc : A.Critical g m) (n : ℕ) (ha : 29 ≤ a)
    (hf : Direction A.S.rg.t (univ : Finset (Site a)) f)
include room hc ha hf

theorem periodic_K_jet (Y : Finset (Site a)) :
    let u := fun s => (torusPath a A g m n f Y s : ℂ)
    D2at u 0 ∧ Jet.J u 0 ≤ starCost a A g m n Y := by
  intro u
  have hh := (torusK_uniform room.toRoom hc n ha).1 Y
  have hy := hf.subset (subset_univ Y)
  have ht : Direction A.S.rg.h Y f :=
    ⟨hy.1,fun _ hi => (hy.2 _ hi).trans room.radii⟩
  have he : u = along (torusK A g m n a Y) 0 f := by
    funext t
    rw [along,zero_add]
    exact Complex.conj_eq_iff_re.mp (torusK_real hc n Y _)
  rw [he]
  refine ⟨smooth_two ((hh.1 0 (periodic_zero _) f ht).1),(J_two_le _ _).trans ?_⟩
  have hfin := ne_top_of_le_ne_top hh.2 (zeroCost_le room.radii Y _ _)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (le_iSup_of_le f (le_iSup_of_le hy le_rfl))

theorem periodic_gas_jet :
    JetGas Adj univ (torusV a A g m n f) (torusPath a A g m n f)
      (vConstant P*ε) (endCost P ε) := by
  refine gas_jet_of_sum room adj_refl (fun _ _ => adj_symm) (fun _ _ => degree _ _) ?_ ?_
    (fun Y => (periodic_K_jet room hc n ha hf Y).1) ?_
  · exact fun i => vPath_jet hc n (hf.2 (rep i) (mem_univ _))
  · intro Y hy t
    simp [torusPath,torusK_supported A g m n Y hy]
  intro x _
  have hu := ((torusK_bounds room.toRoom hc n ha).2).bound x
  unfold rootSum at hu
  refine le_trans (sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left
    (periodic_K_jet room hc n ha hf Y).2 (by positivity)) ?_
  convert! hu using 1

local instance (priority := high) pathEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

theorem terminal_jet (X : Finset (Site a)) :
    let r := terminalPath a A g m n f
    D2at (r X) 0 ∧ Jet.J (r X) 0 ≤ 2^X.card ∧
      Jet.J (fun s => r X s - 1) 0 ≤ 2^X.card * (8/Real.log 2) *
        (vConstant P*ε + 6*endCost P ε) ∧
      ∀ (Y : Finset (Site a)) (d : ℕ), Disjoint X Y → Gap Adj univ X Y d →
        Jet.J (fun s => r (X ∪ Y) s - r X s * r Y s) 0 ≤
          2^(X.card+Y.card) * (8/Real.log 2) * (6*endCost P ε / 2^d) := by
  intro r
  have h := periodic_gas_jet room hc n ha hf
  have he : r = lineRatio Adj univ (torusV a A g m n f) (torusPath a A g m n f) :=
    funext (terminalPath_eq hc n hf.1)
  rw [he]
  obtain ⟨h₁,h₂,h₃⟩ := h.single (subset_univ X)
  exact ⟨h₁,h₂,h₃,fun Y d hd hg => h.connected (subset_univ X) (subset_univ Y) hd hg⟩

end
end ConformalPhi4.Volume
