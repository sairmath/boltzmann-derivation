module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop97PrefixPrimitiveReflection
public import Boltzmann.Estimates.Prop97PrefixRawStrongGeometry
public import Boltzmann.Estimates.Prop1217ActualUniformStrongPairPorts

/-!
# Actual fixed-port strong pairs on the original qualified leaf

The actual leaf's deletion prefix reflects primitive pairs and the literal
raw after-fixing certificate. The SAME retained ports satisfy both physical
near bounds on the original full ALL-edge image of the qualified PLUS support
and original-clock cell. Splitting metadata retain the physical epsilon.
No synthetic after-fixing predicate or exception budget is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818

noncomputable section

/-- Reflect a fixed-port certificate on the exact preimage of its target
cell inside the SAME original leaf support. No containment of the whole
leaf in that target cell is assumed. -/
theorem actual_leaf_primitive_uniform_strong_pair_reflection_on
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (targetD : (word.target leaf.1).incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon) (targetEpsilon : targetD.eps = epsilon)
    (R : Set (Definition94Variables d (word.target leaf.1).incidence))
    (first second : (word.target leaf.1).incidence.Atom)
    (primitive : (word.target leaf.1).incidence.PrimitivePair
      (word.target leaf.1).layers first second)
    (strong : (word.target leaf.1).incidence.ActualUniformStrongPairPorts targetD R first second) :
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input word leaf)
    let originalRestriction := originalBase ∩ (word.trace leaf.1).stateTransport ⁻¹' R
    source.molecule.data.incidence.PrimitivePair source.molecule.data.layers
        ((word.trace leaf.1).retainedAtomEmbedding first)
        ((word.trace leaf.1).retainedAtomEmbedding second) ∧
      source.molecule.data.incidence.ActualUniformStrongPairPorts originalD originalRestriction
        ((word.trace leaf.1).retainedAtomEmbedding first)
        ((word.trace leaf.1).retainedAtomEmbedding second) := by
  intro originalBase originalRestriction
  let trace := word.trace leaf.1
  have originalPrimitive := q97_prefix_primitive_pair_reflection trace first second primitive
  obtain ⟨different, firstEnd, secondEnd, ownerFirst, ownerSecond, shape, freeFirst,
    freeSecond, regularFirst, regularSecond, after, positions, velocities⟩ := strong
  obtain ⟨originalOwnerFirst, originalOwnerSecond, originalShape, originalFreeFirst,
    originalFreeSecond, originalAfter, originalRegularFirst, originalRegularSecond⟩ :=
    q97_prefix_pair_raw_strong_geometry_reflection trace input.full
      first second firstEnd secondEnd
      ⟨ownerFirst, ownerSecond, shape, freeFirst, freeSecond, after, regularFirst, regularSecond⟩
  have threshold : targetD.epsOneMinusUpsilon = originalD.epsOneMinusUpsilon := by
    simp only [SplittingData.epsOneMinusUpsilon, originalEpsilon, targetEpsilon]
  refine ⟨originalPrimitive, ?_, q1218_actual_prefix_portEmbedding trace firstEnd,
    q1218_actual_prefix_portEmbedding trace secondEnd, originalOwnerFirst, originalOwnerSecond,
    originalShape, originalFreeFirst, originalFreeSecond, originalRegularFirst,
    originalRegularSecond, originalAfter, ?_, ?_⟩
  · intro equal
    exact different (trace.retainedAtomEmbedding.injective equal)
  · rintro _ ⟨⟨state, member, rfl⟩, inTarget⟩
    change trace.stateTransport (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full state) ∈ R at inTarget
    have firstPhase := q1218_actual_prefix_portPhase trace input.presentations epsilon
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state)
      member.1.2 firstEnd
    have secondPhase := q1218_actual_prefix_portPhase trace input.presentations epsilon
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state)
      member.1.2 secondEnd
    have bound := positions _ inTarget
    simpa only [firstPhase, secondPhase, threshold] using bound
  · rintro _ ⟨⟨state, member, rfl⟩, inTarget⟩
    change trace.stateTransport (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full state) ∈ R at inTarget
    have firstPhase := q1218_actual_prefix_portPhase trace input.presentations epsilon
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state)
      member.1.2 firstEnd
    have secondPhase := q1218_actual_prefix_portPhase trace input.presentations epsilon
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state)
      member.1.2 secondEnd
    have bound := velocities _ inTarget
    simpa only [firstPhase, secondPhase, threshold] using bound

/-- A certificate on the whole actual leaf reflects throughout its
original support. The target-cell containment follows from stageMap's
actual chart identity, rather than from a supplied support premise. -/
theorem actual_leaf_primitive_uniform_strong_pair_reflection
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (targetD : (word.target leaf.1).incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon) (targetEpsilon : targetD.eps = epsilon)
    (first second : (word.target leaf.1).incidence.Atom)
    (primitive : (word.target leaf.1).incidence.PrimitivePair
      (word.target leaf.1).layers first second)
    (strong : (word.target leaf.1).incidence.ActualUniformStrongPairPorts targetD
      (goodnessContext input word leaf).restriction first second) :
    let originalRestriction := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input word leaf)
    source.molecule.data.incidence.PrimitivePair source.molecule.data.layers
        ((word.trace leaf.1).retainedAtomEmbedding first)
        ((word.trace leaf.1).retainedAtomEmbedding second) ∧
      source.molecule.data.incidence.ActualUniformStrongPairPorts originalD originalRestriction
        ((word.trace leaf.1).retainedAtomEmbedding first)
        ((word.trace leaf.1).retainedAtomEmbedding second) := by
  intro originalRestriction
  obtain ⟨originalPrimitive, originalStrong⟩ :=
    actual_leaf_primitive_uniform_strong_pair_reflection_on input word leaf originalD targetD
      originalEpsilon targetEpsilon (goodnessContext input word leaf).restriction
      first second primitive strong
  refine ⟨originalPrimitive, originalStrong.restrict ?_⟩
  intro state member
  refine ⟨member, ?_⟩
  obtain ⟨realState, inside, rfl⟩ := member
  refine ⟨stageMap (word.trace leaf.1) input.full realState, ⟨realState, inside, rfl⟩, ?_⟩
  simp only [stageMap, MeasurableEquiv.apply_symm_apply]

end
end Boltzmann.HardSphere.Proposition97Qualified
