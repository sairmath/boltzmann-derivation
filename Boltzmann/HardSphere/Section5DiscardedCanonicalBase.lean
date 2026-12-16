module

public import Boltzmann.HardSphere.Section5RetainedCanonicalBase
public import Boltzmann.HardSphere.ExactPenroseEquation517ComplementCarrier

/-!
# The discarded C molecule is the original complementary C-base

No O atom is discarded. The existing restricted complete-deletion
comparison therefore identifies the discarded molecule itself with the
literal complementary original C components, preserving every label.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

abbrev discardedBaseRegion := Finset.univ \ retainedBaseRegion split

/-- The literal complementary original C components, with inherited labels. -/
abbrev discardedPhysicalBase := canonicalComponentRestrictionLabeledMolecule
  (definition510BaseLabeledMolecule (retainedBaseOriginal split)) (discardedBaseRegion split)

/-- The actual canonical discarded molecule of the same original trace. -/
abbrev discardedCanonicalOneLayer := restrictedActualOneLayer (sourceOriginalOneLayer split)
  (split.trace.targetDiscardedComponents s_le_N)

/-- The original forest has no selected O atom in the discarded region. -/
theorem discardedCanonical_isC : (discardedCanonicalOneLayer split).molecule.data.IsCMolecule :=
  (canonicalSourceSplit split).realization.discarded_isCMolecule

/-- Complete deletion on the actual discarded C molecule is the empty chain. -/
def discardedCanonicalDeletion : AllODeletedCMolecule (discardedCanonicalOneLayer split).molecule.data :=
  ⟨_, AllODeletion.done _ (discardedCanonicalOneLayer split).molecule.wellFormed
    (discardedCanonical_isC split)⟩

/-- Discarded original edges are exactly the complementary base edges
under the existing complete-deletion edge reader. -/
theorem sourceOriginal_discarded_edge_iff
    (edge : (sourceOriginalOneLayer split).molecule.data.incidence.Edge) :
    (sourceOriginalOneLayer split).molecule.data.EdgeInMoleculeComponents
        (split.trace.targetDiscardedComponents s_le_N) edge ↔
      (retainedBaseOriginal split).1.data.EdgeInMoleculeComponents
        (discardedBaseRegion split) (definition57AllODeletionEdgeMap split.trace.allODeletion edge) := by
  change (sourceOriginalOneLayer split).molecule.data.incidence.moleculeComponentOfEdge edge ∈
    split.trace.targetDiscardedComponents s_le_N ↔ _
  erw [split.trace.mem_targetDiscardedComponents_iff]
  change ¬ (sourceOriginalOneLayer split).molecule.data.EdgeInMoleculeComponents
    (split.trace.targetRetainedComponents s_le_N) edge ↔ _
  rw [sourceOriginal_retained_edge_iff split]
  simp only [MoleculeData.EdgeInMoleculeComponents, discardedBaseRegion,
    Finset.mem_sdiff, Finset.mem_univ, true_and]

/-- The actual selected terminal is precisely the complementary base region. -/
theorem discardedCanonical_terminalComponentSet :
    split.trace.allODeletion.selectedComponentSet (split.trace.targetDiscardedComponents s_le_N) =
      discardedBaseRegion split := by
  ext component
  induction component using Quotient.inductionOn with
  | _ targetEdge =>
      obtain ⟨sourceEdge, image⟩ := split.trace.allODeletion.edgeMap_surjective targetEdge
      change (retainedBaseOriginal split).1.data.incidence.moleculeComponentOfEdge targetEdge ∈ _ ↔
        (retainedBaseOriginal split).1.data.incidence.moleculeComponentOfEdge targetEdge ∈ _
      rw [← image]
      exact (split.trace.allODeletion.selectedComponentSet_edge_mem_iff
        (split.trace.targetDiscardedComponents s_le_N) sourceEdge).trans
          (sourceOriginal_discarded_edge_iff split sourceEdge)

/-- The discarded molecule is its own C terminal and is physically the
original complementary C-base; all non-root and isolated labels survive. -/
def discardedCanonicalBasePhysicalIso :
    PhysicalLabeledMoleculeIso (discardedCanonicalOneLayer split).molecule (discardedPhysicalBase split) := by
  have compare := split.trace.allODeletion.restrictedPhysicalNormalFormComparison
    (sourceOriginalOneLayer split).molecule (split.trace.targetDiscardedComponents s_le_N)
    (discardedCanonicalDeletion split).deletion
  erw [discardedCanonical_terminalComponentSet split] at compare
  refine ⟨compare.dataIso, ?_⟩
  intro line
  have read := compare.label_map line
  have terminalRead (original : (retainedBaseOriginal split).1.data.incidence.Line) :
      (sourceOriginalOneLayer split).molecule.labels (split.trace.allODeletion.lineEquiv.symm original) =
        definition510BaseLineLabeling (retainedBaseOriginal split) original := by
    have result := split.trace.label_allODeletion_lineEquiv (split.trace.allODeletion.lineEquiv.symm original)
    rw [Equiv.apply_symm_apply] at result
    exact result
  change (sourceOriginalOneLayer split).molecule.labels (split.trace.allODeletion.lineEquiv.symm
    ((canonicalComponentRestrictionRealization (retainedBaseOriginal split).1.wellFormed
      (discardedBaseRegion split)).lineEquiv.symm (compare.dataIso.incidenceIso.lineEquiv line)).1) = _ at read
  rw [terminalRead] at read
  exact read

/-- Exact inherited original label bounds of the discarded molecule. -/
theorem discardedCanonical_labelBounds (line : (discardedCanonicalOneLayer split).molecule.data.incidence.Line) :
    (discardedCanonicalOneLayer split).molecule.labels line ∈ Finset.Icc 1 N :=
  restrictedActual_labelBounds (sourceOriginalOneLayer split) (split.trace.targetDiscardedComponents s_le_N)
    (definition510CreationTrace_labelBounds (sourceOriginalOneLayer split) split.trace) line

/-- The actual discarded C molecule on its original literal physical subset. -/
def discardedCanonicalCMolecule : Definition53OneLayerCMolecule N ell where
  data := (discardedCanonicalOneLayer split).molecule.data
  wellFormed := (discardedCanonicalOneLayer split).molecule.wellFormed
  isCMolecule := discardedCanonical_isC split
  layer_positive := (discardedCanonicalOneLayer split).layer_positive
  lowestLayer_eq := (discardedCanonicalOneLayer split).lowestLayer_eq
  highestLayer_eq := (discardedCanonicalOneLayer split).highestLayer_eq
  particleSet := definition510Equation517LabeledMoleculeParticleSubset N (discardedCanonicalOneLayer split).molecule
  lineLabelEquiv := definition510Equation517LabeledMoleculeLineLabelEquiv
    (discardedCanonicalOneLayer split).molecule (by
      intro label member
      obtain ⟨line, rfl⟩ := ((discardedCanonicalOneLayer split).molecule.labels.mem_labelSet label).mp member
      exact discardedCanonical_labelBounds split line)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
