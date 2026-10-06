module

public import Boltzmann.HardSphere.AlexanderMaximalPieceCoverage
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Connectedness of finite actual piece-closure covers

On a preconnected set covered by finitely many closed carriers, an owner
which agrees whenever two carriers meet is constant on all carriers meeting
the set. This is an intersection and connectedness argument, not a
cardinality identification.

The reduction application uses the actual maximal piece attached to every
edge. These closures cover the closed horizon for each physical particle,
and every represented piece has a closure point in that horizon. The
resulting line-map injectivity theorem is explicitly CONDITIONAL on local
closure gluing. It is only a topological helper: the physical collision and
noncollision laws must still discharge that gluing premise. In particular,
local closed-window admissibility alone is not asserted to suffice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Set
open scoped NNReal

/-- A finite closed cover cannot separate two owners if every actual
intersection inside the preconnected carrier equates those owners. -/
theorem alexander_finiteClosedCover_owner_eq
    {X I Owner : Type*} [TopologicalSpace X] [Finite I]
    (window : Set X) (connected : IsPreconnected window)
    (carrier : I → Set X) (closed : ∀ i, IsClosed (carrier i))
    (cover : window ⊆ ⋃ i, carrier i) (owner : I → Owner)
    (glue : ∀ i j x, x ∈ window → x ∈ carrier i → x ∈ carrier j → owner i = owner j)
    (i j : I) (firstMeets : (window ∩ carrier i).Nonempty)
    (secondMeets : (window ∩ carrier j).Nonempty) : owner i = owner j := by
  classical
  by_contra different
  let left : Set X := ⋃ k : {k : I // owner k = owner i}, carrier k.1
  let right : Set X := ⋃ k : {k : I // owner k ≠ owner i}, carrier k.1
  have leftClosed : IsClosed left := isClosed_iUnion_of_finite (fun k => closed k.1)
  have rightClosed : IsClosed right := isClosed_iUnion_of_finite (fun k => closed k.1)
  have covers : window ⊆ left ∪ right := by
    intro x member
    obtain ⟨k, hk⟩ := mem_iUnion.mp (cover member)
    by_cases same : owner k = owner i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k, same⟩, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, same⟩, hk⟩)
  have meetsLeft : (window ∩ left).Nonempty := by
    obtain ⟨x, hx, hi⟩ := firstMeets
    exact ⟨x, hx, mem_iUnion.mpr ⟨⟨i, rfl⟩, hi⟩⟩
  have meetsRight : (window ∩ right).Nonempty := by
    obtain ⟨x, hx, hj⟩ := secondMeets
    exact ⟨x, hx, mem_iUnion.mpr ⟨⟨j, Ne.symm different⟩, hj⟩⟩
  obtain ⟨x, hx, hl, hr⟩ := isPreconnected_closed_iff.mp connected
    left right leftClosed rightClosed covers meetsLeft meetsRight
  obtain ⟨a, ha⟩ := mem_iUnion.mp hl
  obtain ⟨b, hb⟩ := mem_iUnion.mp hr
  exact b.2 ((glue a.1 b.1 x hx ha hb).symm.trans a.2)

/-- Conditional topological descent: local equality of line owners at
same-particle closure intersections forces global line-particle injectivity.
The closure-gluing condition must be proved from the physical laws separately;
it is not added to or assumed by the underlying reduction certificate. -/
theorem TopologicalReduction.lineParticle_injective_of_closure_gluing
    {d N : ℕ} {data : MoleculeData} {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction data ε γ τ)
    (glue : ∀ (first second : data.incidence.Edge) (t : ℝ≥0),
      t ∈ reductionTimeWindow data τ →
      reduction.lineParticle (data.incidence.lineOfEdge first) =
        reduction.lineParticle (data.incidence.lineOfEdge second) →
      t ∈ closure (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf first)).1.times →
      t ∈ closure (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf second)).1.times →
      data.incidence.lineOfEdge first = data.incidence.lineOfEdge second) :
    Function.Injective reduction.lineParticle := by
  classical
  intro firstLine secondLine sameParticle
  let p := reduction.lineParticle firstLine
  let carrier : data.incidence.Edge → Set ℝ≥0 := fun edge =>
    if reduction.lineParticle (data.incidence.lineOfEdge edge) = p then
      closure (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.times
    else ∅
  have closed : ∀ edge, IsClosed (carrier edge) := by
    intro edge
    dsimp only [carrier]
    split_ifs
    · exact isClosed_closure
    · exact isClosed_empty
  have cover : reductionTimeWindow data τ ⊆ ⋃ edge, carrier edge := by
    intro t ht
    obtain ⟨edge, owner, member⟩ := reduction.exists_edge_at_particle_time p t ht.2
    refine mem_iUnion.mpr ⟨edge, ?_⟩
    simp only [carrier, owner, ite_true]
    exact subset_closure member
  have localGlue : ∀ first second t, t ∈ reductionTimeWindow data τ →
      t ∈ carrier first → t ∈ carrier second →
      data.incidence.lineOfEdge first = data.incidence.lineOfEdge second := by
    intro first second t ht hf hs
    have firstOwner : reduction.lineParticle (data.incidence.lineOfEdge first) = p := by
      by_contra different
      simp only [carrier, different, ite_false, mem_empty_iff_false] at hf
    have secondOwner : reduction.lineParticle (data.incidence.lineOfEdge second) = p := by
      by_contra different
      simp only [carrier, different, ite_false, mem_empty_iff_false] at hs
    simp only [carrier, firstOwner, ite_true] at hf
    simp only [carrier, secondOwner, ite_true] at hs
    exact glue first second t ht (firstOwner.trans secondOwner.symm) hf hs
  let first := (reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf firstLine).1
  let second := (reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf secondLine).1
  have firstOwner : data.incidence.lineOfEdge first = firstLine :=
    reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf firstLine
  have secondOwner : data.incidence.lineOfEdge second = secondLine :=
    reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf secondLine
  have firstParticle : reduction.lineParticle (data.incidence.lineOfEdge first) = p := by
    rw [firstOwner]
  have secondParticle : reduction.lineParticle (data.incidence.lineOfEdge second) = p := by
    rw [secondOwner]
    exact sameParticle.symm
  have firstMeets : (reductionTimeWindow data τ ∩ carrier first).Nonempty := by
    obtain ⟨t, touches, within⟩ :=
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf first)).1.closureMeetsHorizon
    refine ⟨t, within, ?_⟩
    simpa only [carrier, firstParticle, ite_true] using touches
  have secondMeets : (reductionTimeWindow data τ ∩ carrier second).Nonempty := by
    obtain ⟨t, touches, within⟩ :=
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf second)).1.closureMeetsHorizon
    refine ⟨t, within, ?_⟩
    simpa only [carrier, secondParticle, ite_true] using touches
  have equal := alexander_finiteClosedCover_owner_eq (reductionTimeWindow data τ)
    isPreconnected_Icc carrier closed cover data.incidence.lineOfEdge localGlue
      first second firstMeets secondMeets
  exact firstOwner.symm.trans (equal.trans secondOwner)

end Boltzmann.Molecule
