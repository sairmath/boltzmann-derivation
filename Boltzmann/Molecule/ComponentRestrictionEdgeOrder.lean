module

public import Boltzmann.Molecule.ComponentRestrictionPrecedes
public import Boltzmann.Molecule.EdgeOrder

/-!
# Exact edge order under complete-component restriction

The literal edge equivalence of a `ComponentRestrictionRealization` preserves
and reflects serial steps and their strict transitive closure. Every source
predecessor of a retained edge is itself retained, so the same edge equivalence
induces an exact equivalence of predecessor fibers, not merely an equality of
their cardinalities. Consequently the bottom-to-top edge position used by the
physical possible-overlap order is unchanged.

The direction is the paper's `descendant < ancestor` convention (Definitions
3.1--3.11 and Proposition 5.10, proof part 4, page 46). No labels, clocks,
overlap-order assumptions, or additional restriction package are introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

noncomputable section

variable {source target : MoleculeData}
variable {components : Finset source.incidence.MoleculeComponent}

/-- A serial step is preserved and reflected by the actual retained-edge
equivalence; its intermediate atom is retained by incidence. -/
theorem serialNext_iff
    (realization : ComponentRestrictionRealization source target components)
    (lower upper : ComponentRestrictionEdge source components) :
    target.incidence.SerialNext (realization.edgeEquiv lower)
        (realization.edgeEquiv upper) ↔
      source.incidence.SerialNext lower.1 upper.1 := by
  constructor
  · rintro ⟨atom, hserial⟩
    let retainedAtom := realization.atomEquiv.symm atom
    refine ⟨retainedAtom.1, ?_⟩
    apply (realization.serialAt_iff retainedAtom lower upper).mp
    simpa only [retainedAtom, Equiv.apply_symm_apply] using hserial
  · rintro ⟨atom, hserial⟩
    let retainedAtom :=
      ComponentRestrictionAtom.ofEdgeAt lower atom .bottom hserial.1
    exact ⟨realization.atomEquiv retainedAtom,
      (realization.serialAt_iff retainedAtom lower upper).mpr hserial⟩

/-- Retention is constant along each nonempty bottom-to-top edge path.
This is derived from complete-component ownership. -/
theorem edge_mem_iff_of_edgePrecedes
    (_realization : ComponentRestrictionRealization source target components)
    {lower upper : source.incidence.Edge}
    (hprecedes : source.incidence.EdgePrecedes lower upper) :
    lower ∈ source.edgesInMoleculeComponents components ↔
      upper ∈ source.edgesInMoleculeComponents components := by
  rw [source.mem_edgesInMoleculeComponents_iff,
    source.mem_edgesInMoleculeComponents_iff]
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [(source.incidence.moleculeComponentOfEdge_eq_iff lower upper).mpr
    (RawIncidence.sameMoleculeComponent_of_edgePrecedes hprecedes)]

private theorem edgePath_map
    (realization : ComponentRestrictionRealization source target components)
    {lower upper : source.incidence.Edge}
    (walk : Relation.TransGen source.incidence.SerialNext lower upper) :
    ∀ (hlower : lower ∈ source.edgesInMoleculeComponents components)
      (hupper : upper ∈ source.edgesInMoleculeComponents components),
      Relation.TransGen target.incidence.SerialNext
        (realization.edgeEquiv ⟨lower, hlower⟩)
        (realization.edgeEquiv ⟨upper, hupper⟩) := by
  induction walk with
  | single hnext =>
      intro hlower hupper
      exact .single
        ((realization.serialNext_iff ⟨_, hlower⟩ ⟨_, hupper⟩).mpr hnext)
  | tail _ hnext ih =>
      intro hlower hupper
      have hmiddle := (realization.edge_mem_iff_of_edgePrecedes
        (Relation.TransGen.single hnext)).mpr hupper
      exact (ih hlower hmiddle).tail
        ((realization.serialNext_iff ⟨_, hmiddle⟩ ⟨_, hupper⟩).mpr hnext)

/-- Exact strict bottom-to-top order equivalence on literal retained source
edges. Intermediate source edges need not be separately supplied. -/
theorem edgePrecedes_iff
    (realization : ComponentRestrictionRealization source target components)
    (lower upper : ComponentRestrictionEdge source components) :
    target.incidence.EdgePrecedes (realization.edgeEquiv lower)
        (realization.edgeEquiv upper) ↔
      source.incidence.EdgePrecedes lower.1 upper.1 := by
  constructor
  · intro hprecedes
    change Relation.TransGen target.incidence.SerialNext
      (realization.edgeEquiv lower) (realization.edgeEquiv upper) at hprecedes
    have hlift := hprecedes.lift
      (fun edge => (realization.edgeEquiv.symm edge).1)
      (by
        intro first second hnext
        apply (realization.serialNext_iff
          (realization.edgeEquiv.symm first)
          (realization.edgeEquiv.symm second)).mp
        simpa only [Equiv.apply_symm_apply] using hnext)
    simpa only [Function.onFun, RawIncidence.EdgePrecedes,
      Equiv.symm_apply_apply] using hlift
  · intro hprecedes
    exact edgePath_map realization hprecedes lower.2 upper.2

/-- Decoder form of the exact strict edge-order equivalence for arbitrary
actual target edges. -/
theorem edgePrecedes_iff_source
    (realization : ComponentRestrictionRealization source target components)
    (lower upper : target.incidence.Edge) :
    target.incidence.EdgePrecedes lower upper ↔
      source.incidence.EdgePrecedes (realization.edgeEquiv.symm lower).1
        (realization.edgeEquiv.symm upper).1 := by
  simpa only [Equiv.apply_symm_apply] using realization.edgePrecedes_iff
    (realization.edgeEquiv.symm lower) (realization.edgeEquiv.symm upper)

/-- The exact predecessor fibers are identified by the SAME actual retained
edge equivalence. In particular, no source predecessor is discarded. -/
def edgePredecessorEquiv
    (realization : ComponentRestrictionRealization source target components)
    (edge : ComponentRestrictionEdge source components) :
    {earlier : source.incidence.Edge //
        earlier ∈ realization.sourceWellFormed.linePathWellFormed.edgePredecessors
          edge.1} ≃
      {earlier : target.incidence.Edge //
        earlier ∈ realization.targetWellFormed.linePathWellFormed.edgePredecessors
          (realization.edgeEquiv edge)} where
  toFun earlier := by
    have hprecedes :=
      (realization.sourceWellFormed.linePathWellFormed.mem_edgePredecessors
        edge.1 earlier.1).mp earlier.2
    have hretained :=
      (realization.edge_mem_iff_of_edgePrecedes hprecedes).mpr edge.2
    let retainedEarlier : ComponentRestrictionEdge source components :=
      ⟨earlier.1, hretained⟩
    refine ⟨realization.edgeEquiv retainedEarlier, ?_⟩
    apply (realization.targetWellFormed.linePathWellFormed.mem_edgePredecessors
      (realization.edgeEquiv edge) (realization.edgeEquiv retainedEarlier)).mpr
    exact (realization.edgePrecedes_iff retainedEarlier edge).mpr hprecedes
  invFun earlier := by
    let retainedEarlier := realization.edgeEquiv.symm earlier.1
    refine ⟨retainedEarlier.1, ?_⟩
    apply (realization.sourceWellFormed.linePathWellFormed.mem_edgePredecessors
      edge.1 retainedEarlier.1).mpr
    apply (realization.edgePrecedes_iff retainedEarlier edge).mp
    have hprecedes :=
      (realization.targetWellFormed.linePathWellFormed.mem_edgePredecessors
        (realization.edgeEquiv edge) earlier.1).mp earlier.2
    simpa only [retainedEarlier, Equiv.apply_symm_apply] using hprecedes
  left_inv earlier := by
    apply Subtype.ext
    change (realization.edgeEquiv.symm
      (realization.edgeEquiv ⟨earlier.1, _⟩)).1 = earlier.1
    rw [realization.edgeEquiv.symm_apply_apply]
  right_inv earlier := by
    apply Subtype.ext
    change realization.edgeEquiv
      ⟨(realization.edgeEquiv.symm earlier.1).1, _⟩ = earlier.1
    exact realization.edgeEquiv.apply_symm_apply earlier.1

/-- Exact equality of the source and local serial-position coordinate used
by the physical possible-overlap order. Empty one-edge lines are included. -/
theorem edgePosition_map
    (realization : ComponentRestrictionRealization source target components)
    (edge : ComponentRestrictionEdge source components) :
    realization.targetWellFormed.linePathWellFormed.edgePosition
        (realization.edgeEquiv edge) =
      realization.sourceWellFormed.linePathWellFormed.edgePosition edge.1 := by
  classical
  unfold RawIncidence.LinePathWellFormed.edgePosition
  calc
    (realization.targetWellFormed.linePathWellFormed.edgePredecessors
        (realization.edgeEquiv edge)).card =
        Fintype.card {earlier : target.incidence.Edge //
          earlier ∈ realization.targetWellFormed.linePathWellFormed.edgePredecessors
            (realization.edgeEquiv edge)} :=
      (Fintype.card_coe _).symm
    _ = Fintype.card {earlier : source.incidence.Edge //
          earlier ∈ realization.sourceWellFormed.linePathWellFormed.edgePredecessors
            edge.1} :=
      (Fintype.card_congr (realization.edgePredecessorEquiv edge)).symm
    _ = (realization.sourceWellFormed.linePathWellFormed.edgePredecessors
        edge.1).card :=
      Fintype.card_coe _

/-- Serial-position equality expressed through the decoder of an arbitrary
actual local edge. -/
theorem edgePosition_eq_source
    (realization : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) :
    realization.targetWellFormed.linePathWellFormed.edgePosition edge =
      realization.sourceWellFormed.linePathWellFormed.edgePosition
        (realization.edgeEquiv.symm edge).1 := by
  simpa only [Equiv.apply_symm_apply] using
    realization.edgePosition_map (realization.edgeEquiv.symm edge)

end

end Boltzmann.Molecule.ComponentRestrictionRealization
