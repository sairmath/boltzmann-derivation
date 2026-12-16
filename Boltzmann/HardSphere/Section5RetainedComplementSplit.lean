module

public import Boltzmann.HardSphere.Section5ComplementComponentRecovery
public import Boltzmann.HardSphere.Section5DiscardedCanonicalBase

/-!
# Exact physical split after replacing the complement

The creation trace constructed from the retained chain yields an original
physical source and its canonical split. Both canonical restrictions recover
the requested summands by the existing complete physical restriction maps.
This is an existence producer, with no assumed trace or output certificate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (right : Definition57OneLayerMolecule ell)
  (rightLabels : right.molecule.labels.labelSet = Finset.Icc 1 N \ (retainedPhysicalBase split).labels.labelSet)

variable {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G} {target : LabeledMolecule}
  (trace : Definition510CreationTrace base G schedule target)
  (iso : PhysicalLabeledMoleculeIso (retainedComplementCreatedUnion split right rightLabels).molecule target)

/-- Full physical recovery of the original retained molecule from the new trace. -/
def retainedComplementCreated_retainedPhysicalIso :
    PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer split).molecule
      (canonicalComponentRestrictionLabeledMolecule target (trace.targetRetainedComponents s_le_N)) :=
  (LabeledMolecule.disjointUnionLeftCanonicalRestrictionPhysicalIso
    (retainedCanonicalOneLayer split).molecule right.molecule
    (definition57OneLayerDisjointUnion_bounds_eq (retainedCanonicalOneLayer split) right)
    (by rw [retainedCanonical_labelSet_eq_base]; exact retainedComplement_labels_disjoint split right rightLabels)).trans
      (iso.canonicalComponentRestrictionPhysicalIsoOfMapEq _ _
        (retainedComplementCreated_retained_map split right rightLabels trace iso))

/-- Full physical recovery of the specified complementary C-molecule. -/
def retainedComplementCreated_discardedPhysicalIso :
    PhysicalLabeledMoleculeIso right.molecule
      (canonicalComponentRestrictionLabeledMolecule target (trace.targetDiscardedComponents s_le_N)) :=
  (LabeledMolecule.disjointUnionRightCanonicalRestrictionPhysicalIso
    (retainedCanonicalOneLayer split).molecule right.molecule
    (definition57OneLayerDisjointUnion_bounds_eq (retainedCanonicalOneLayer split) right)
    (by rw [retainedCanonical_labelSet_eq_base]; exact retainedComplement_labels_disjoint split right rightLabels)).trans
      (iso.canonicalComponentRestrictionPhysicalIsoOfMapEq _ _
        (retainedComplementCreated_discarded_map split right rightLabels trace iso))

/-- Arbitrary bounded complementary C-molecules occur with exactly the
same physical retained molecule in a genuine original creation split. -/
theorem exists_retainedComplement_split
    (rightC : right.molecule.data.IsCMolecule)
    (rightNoLinks : right.molecule.data.incidence.linkCount = 0)
    (rightBounds : ∀ component, physicalComponentBound right.molecule
      parameters.Lambda parameters.Gamma component)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N
      ).AllRootComponentsSmall parameters.Lambda split.source.2.1.1) :
    ∃ result : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N,
      Nonempty (PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer split).molecule
        (retainedCanonicalOneLayer result).molecule) ∧
      Nonempty (PhysicalLabeledMoleculeIso right.molecule (discardedCanonicalOneLayer result).molecule) ∧
      Nonempty (PhysicalLabeledMoleculeIso (retainedComplementCreatedUnion split right rightLabels).molecule
        result.source.2.2.1) := by
  obtain ⟨target, iso, schedule, ⟨trace⟩⟩ := exists_retainedComplement_creationTrace
    split right rightLabels rightC rightNoLinks rightBounds small
  let source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N :=
    ⟨retainedComplementCBase split right rightLabels rightC rightNoLinks rightBounds,
      retainedComplementSelectionForest split right rightLabels rightC rightNoLinks rightBounds small,
      target, schedule, ⟨trace⟩⟩
  let result := definition510Equation526PhysicalCanonicalSplitBoundary source split.two_le_Lambda schedule trace
  refine ⟨result, ?_, ?_, ⟨iso⟩⟩
  · exact ⟨retainedComplementCreated_retainedPhysicalIso split right rightLabels trace iso⟩
  · exact ⟨retainedComplementCreated_discardedPhysicalIso split right rightLabels trace iso⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
