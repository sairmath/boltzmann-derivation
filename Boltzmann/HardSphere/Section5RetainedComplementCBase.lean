module

public import Boltzmann.HardSphere.Section5PhysicalComponentBounds
public import Boltzmann.HardSphere.Section5RetainedBaseActualFactors
public import Boltzmann.HardSphere.ExactPenroseEquation517ComplementCarrier
public import Boltzmann.HardSphere.Definition57DisjointUnionODeletion

/-!
# Construct the bounded full C-base after replacing the complement

Keep the actual retained C-region and adjoin any bounded complementary
one-layer C-molecule with the exact missing physical labels. The result is
an inhabitant of the ORIGINAL equation-(5.25) bounded physical base carrier.
All original labels, component caps and the no-initial-link condition are
proved for the constructed union; none is a certificate about its output.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

/-- Package an existing full-label C-molecule without changing its data or labels. -/
def boundedPhysicalCOfLabeled {N ell Lambda Gamma : ℕ}
    (M : Definition57OneLayerMolecule ell) (onlyC : M.molecule.data.IsCMolecule)
    (noLinks : M.molecule.data.incidence.linkCount = 0)
    (labelsFull : M.molecule.labels.labelSet = Finset.Icc 1 N)
    (bounds : ∀ component, physicalComponentBound M.molecule Lambda Gamma component) :
    Definition55BoundedFullPhysicalOneLayerCMolecule N ell Lambda Gamma := by
  let molecule : Definition53OneLayerCMolecule N ell := {
    data := M.molecule.data
    wellFormed := M.molecule.wellFormed
    isCMolecule := onlyC
    layer_positive := M.layer_positive
    lowestLayer_eq := M.lowestLayer_eq
    highestLayer_eq := M.highestLayer_eq
    particleSet := definition510Equation517LabeledMoleculeParticleSubset N M.molecule
    lineLabelEquiv := definition510Equation517LabeledMoleculeLineLabelEquiv M.molecule
      (by rw [labelsFull]) }
  refine ⟨⟨⟨molecule, noLinks⟩, ?_⟩, bounds⟩
  ext label
  change label ∈ definition510Equation517LabeledMoleculeParticleSubset N M.molecule ↔ label ∈ Finset.univ
  rw [mem_definition510Equation517LabeledMoleculeParticleSubset_iff, labelsFull]
  exact iff_of_true label.2 (Finset.mem_univ label)

/-- The full base packaging preserves the entire labeled molecule literally. -/
theorem boundedPhysicalCOfLabeled_labeled {N ell Lambda Gamma : ℕ}
    (M : Definition57OneLayerMolecule ell) (onlyC : M.molecule.data.IsCMolecule)
    (noLinks : M.molecule.data.incidence.linkCount = 0)
    (labelsFull : M.molecule.labels.labelSet = Finset.Icc 1 N)
    (bounds : ∀ component, physicalComponentBound M.molecule Lambda Gamma component) :
    definition55BoundedFullPhysicalOneLayerCMoleculeLabeled
      (boundedPhysicalCOfLabeled M onlyC noLinks labelsFull bounds) = M.molecule := by
  change LabeledMolecule.mk _ _ _ = LabeledMolecule.mk _ _ _
  congr 1

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (right : Definition57OneLayerMolecule ell)
  (rightLabels : right.molecule.labels.labelSet = Finset.Icc 1 N \ (retainedPhysicalBase split).labels.labelSet)

private theorem retainedBase_labelSet_subset :
    (retainedPhysicalBase split).labels.labelSet ⊆ Finset.Icc 1 N := by
  intro label member
  obtain ⟨line, rfl⟩ := ((retainedPhysicalBase split).labels.mem_labelSet label).mp member
  obtain ⟨original, rfl⟩ := (retainedBaseRestriction split).lineEquiv.surjective line
  rw [retainedBase_labels]
  exact ((retainedBaseOriginal split).1.particleLabel original.1).2

include rightLabels in
/-- The actual retained base and the supplied literal complement have disjoint labels. -/
theorem retainedComplement_labels_disjoint :
    Disjoint (retainedPhysicalBase split).labels.labelSet right.molecule.labels.labelSet := by
  rw [rightLabels]
  exact Finset.disjoint_left.mpr (fun _ kept dropped => (Finset.mem_sdiff.mp dropped).2 kept)

/-- The genuine complete union with its unchanged physical layer and labels. -/
abbrev retainedComplementCUnion : Definition57OneLayerMolecule ell :=
  definition57OneLayerDisjointUnion (retainedCBaseOneLayer split) right
    (retainedComplement_labels_disjoint split right rightLabels)

/-- The constructed union covers every ambient physical label exactly once. -/
theorem retainedComplementCUnion_labelSet :
    (retainedComplementCUnion split right rightLabels).molecule.labels.labelSet = Finset.Icc 1 N := by
  rw [LabeledMolecule.disjointUnion_labelSet, rightLabels]
  exact Finset.union_sdiff_of_subset (retainedBase_labelSet_subset split)

/-- The actual bounded full physical C-base obtained by replacing the
discarded molecule. All hypotheses describe only the supplied complement. -/
def retainedComplementCBase
    (rightC : right.molecule.data.IsCMolecule)
    (rightNoLinks : right.molecule.data.incidence.linkCount = 0)
    (rightBounds : ∀ component, physicalComponentBound right.molecule
      parameters.Lambda parameters.Gamma component) :
    Definition510Equation525PhysicalBase N ell parameters := by
  let union := retainedComplementCUnion split right rightLabels
  have onlyC : union.molecule.data.IsCMolecule :=
    MoleculeData.disjointUnionData_isCMolecule _ _ _
      ((retainedBaseRestriction split).target_isCMolecule (retainedBaseOriginal split).1.isCMolecule) rightC
  have noLinks : union.molecule.data.incidence.linkCount = 0 := by
    change (retainedPhysicalBase split).data.incidence.linkCount + right.molecule.data.incidence.linkCount = 0
    rw [(retainedBaseRestriction split).target_linkCount_eq_zero_of_source split.source.1.linkCount_eq_zero,
      rightNoLinks]
  have keptBounds : ∀ component, physicalComponentBound (retainedPhysicalBase split)
      parameters.Lambda parameters.Gamma component :=
    physicalComponentBounds_restriction (definition510BaseLabeledMolecule (retainedBaseOriginal split))
      (retainedBaseRegion split) parameters.Lambda parameters.Gamma split.source.1.allComponentsBounded
  have bounds : ∀ component, physicalComponentBound union.molecule parameters.Lambda parameters.Gamma component :=
    physicalComponentBounds_disjointUnion _ _ _ _ parameters.Lambda parameters.Gamma keptBounds rightBounds
  exact boundedPhysicalCOfLabeled union onlyC noLinks
    (retainedComplementCUnion_labelSet split right rightLabels) bounds

/-- The equation-(5.25) base still is the literal constructed union. -/
theorem retainedComplementCBase_labeled
    (rightC : right.molecule.data.IsCMolecule)
    (rightNoLinks : right.molecule.data.incidence.linkCount = 0)
    (rightBounds : ∀ component, physicalComponentBound right.molecule
      parameters.Lambda parameters.Gamma component) :
    definition55BoundedFullPhysicalOneLayerCMoleculeLabeled
      (retainedComplementCBase split right rightLabels rightC rightNoLinks rightBounds) =
      (retainedComplementCUnion split right rightLabels).molecule :=
  boundedPhysicalCOfLabeled_labeled _ _ _
    (retainedComplementCUnion_labelSet split right rightLabels) _

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
