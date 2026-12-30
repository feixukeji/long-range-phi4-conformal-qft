import ConformalPhi4.Point.ClusterMark
import ConformalPhi4.Point.Grouping

/-! 把任意构型的实际裸矩接到任意阶标记递推。起始时已经相接的
标签合成一项。非单点簇的费用不依赖构型和层数。 -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Limit Classical Dynamics FSp
open Dynamics.Frame EndPoint Labels
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B : ℝ} {A : D.Dynamics P ε}
  {n : ℕ} {F : Dynamics.Frame A g μ C B} {U : PairPlan P} {ν : Law}
  {b : Fin n → Blk} {x : Fin n → E3} {s : Finset (Fin n)}

def root (b : Fin n → Blk) (s : Finset (Fin n)) : Blk :=
  if h : s.Nonempty then b h.choose else Δ₀

lemma root_mem (b : Fin n → Blk) (hs : s.Nonempty) : root b s ∈ s.image b := by
  rw [root,dif_pos hs]
  exact mem_image_of_mem _ hs.choose_spec

lemma root_single (b : Fin n → Blk) (i : Fin n) : root b {i} = b i := by
  have h := root_mem b (singleton_nonempty i)
  simpa using h

def blocksFor (b : Fin n → Blk) (s : Finset (Fin n)) (i : s) : ↥(s.image b) :=
  ⟨b i,mem_image_of_mem _ i.property⟩

def beginMark (A : D.Dynamics P ε) (g μ : ℝ) (x : Fin n → E3) (b : Fin n → Blk)
    (s : Finset (Fin n)) := rawBlock A g μ (s.image b) x (blocksFor b s)

lemma begin_single (A : D.Dynamics P ε) (g μ : ℝ) (x : Fin n → E3) (b : Fin n → Blk)
    (i : Fin n) : beginMark A g μ x b {i} = wickData A g μ 0 (b i) (x i) .linear := by
  unfold beginMark
  generalize hb : blocksFor b {i} = β
  clear hb
  generalize he : ({i} : Finset (Fin n)).image b = X at β ⊢
  rw [image_singleton] at he
  subst X
  exact rawBlock_one ..

structure Start (A : D.Dynamics P ε) (g μ : ℝ) (x : Fin n → E3) (b : Fin n → Blk) where
  site : ∀ i, (b i).lev = 0
  cube_mem : ∀ i, x i ∈ cube (b i).pos
  v : ∀ s, RealAt A (root b s)
  data : ∀ s ∈ initialParts P.L b univ, (v s).val.val = beginMark A g μ x b s
  sign : ∀ s ∈ initialParts P.L b univ, Parity A ((-1:ℂ)^s.card) (v s).val.val
  size : ∀ s ∈ initialParts P.L b univ, Spare (v s).val (clusterTotal A n)

theorem start_exists (F : Dynamics.Frame A g μ C B) (hb : ∀ i, (b i).lev = 0)
    (hx : ∀ i, x i ∈ cube (b i).pos) : Nonempty (Start A g μ x b) := by
  have h (s) (hs : s ∈ initialParts P.L b univ) :=
    cluster_input F (initial_poly hs (fun i _ => hb i))
      (root_mem b (piece_subset (initial_parts ..) hs).1)
      (card_image_le.trans (show s.card ≤ n by simpa using card_le_univ s))
      x (blocksFor b s) (fun i => hx i)
  choose! v hv hp ht using h
  exact ⟨⟨hb,hx,v,hv,hp,ht⟩⟩

namespace Start
variable (p : Start A g μ x b)

def input (s : Finset (Fin n)) : Family A := A.representative (p.v s).val

lemma input_data (hs : s ∈ initialParts P.L b univ) :
    values (p.input s) = beginMark A g μ x b s :=
  (rep_eq (p.v s).val).trans (p.data s hs)

lemma pinned (hs : s ∈ initialParts P.L b univ) :
    PinnedAt A (root b s) (s.image b) (p.input s) :=
  cluster_pinned (initial_poly hs (fun i _ => p.site i))
    (root_mem b (piece_subset (initial_parts ..) hs).1) (p.data s hs)

lemma read (φ : Sm) :
    (∏ s ∈ initialParts P.L b univ, observable A g μ (s.image b) (values (p.input s)) φ) =
      (Limit.productAt x φ:ℂ) := by
  rw [Limit.productAt,Complex.ofReal_prod,← product_of_parts (initial_parts P.L b univ)]
  refine prod_congr rfl fun t ht => ?_
  rw [p.input_data ht]
  exact cluster_read A g μ x (blocksFor b t) (fun i => p.cube_mem i) φ

variable [NeZero P.L]

def runs (q k : ℕ) :=
  initialRead A g μ (root b) p.input (initialParts P.L b univ) q k

theorem limit (d : WardCase F U ν) (k l : ℕ) :
    Tendsto (fun q => p.runs q (k+l)) atTop (𝓝 (rawMoment d.data k l x : ℂ)) :=
  initial_product (fun _ hs => p.pinned hs) (fun _ hs _ ht hn => initial_apart hs ht hn)
    d k l x p.read

theorem bare_limit (d : WardCase F U ν) (k : ℕ) :
    Tendsto (fun q => ‖p.runs q (k+k)‖) atTop (𝓝 |bareKernel d.data k (fun i => euclid (x i))|) := by
  have h := (p.limit d k k).norm
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  exact h

end Start
end
end ConformalPhi4.Point
