module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomFixedEnds
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# Original inherited boundary phases recovered from arbitrary actual cut pairs

Locked arXiv:2408.07818v3, Definition 8.12
and Proposition 9.3(1), printed pages 71--74 and 78--79.

The original fixed F.bottom0 is recovered from the literal bottom0 of the
actual free output, and the original fixed G.top1 from the literal top1
of the actual fixed output. Both identities hold for EVERY pair of actual
raw output states: no original-reader image, new-copy agreement, contact,
source identity or AE premise is used. Each original fixed endpoint uses
its own inherited summand, independently of the newly created fixed ends.

Only actual fixed membership is needed at each endpoint. The fixed-output
statement additionally uses the two-atom exhaustion to identify its atom
as G. No bond, no-empty, complete fixed-end classification, positivity,
dimension, all-C or phase-alignment hypothesis is introduced. These are
coordinate readbacks, not an every-boundary source disintegration theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedRecoveredInheritedBoundary

open Classical
open RawIncidence.OvSegment
open GeneralCutRaw GeneralCutLinePath GeneralCutFixedData GeneralCutOriginalFactors
open GeneralCutPhaseEmbedding GeneralCutRawStateRecovery
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors

noncomputable section

private theorem target_boundary_edge_decode
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    {atom : target.incidence.Atom}
    (original : source.incidence.Definition73AtomBranchPresentation
      (restriction.atomEquiv.symm atom).val) :
    (restriction.edgeEquiv.symm
      ((restriction.targetAtomBranchPresentation original).bottomEdgeAtSlot 0)).val =
        source.incidence.portEdge original.bottomFirst ∧
    (restriction.edgeEquiv.symm
      ((restriction.targetAtomBranchPresentation original).topEdgeAtSlot 1)).val =
        source.incidence.portEdge original.topSecond := by
  let presentation := restriction.targetAtomBranchPresentation original
  have inverseEdge (port : target.incidence.Port) :
      (restriction.edgeEquiv.symm (target.incidence.portEdge port)).val =
        source.incidence.portEdge (restriction.portEquiv.symm port).val := by
    have mapped := restriction.portEdge_map (restriction.portEquiv.symm port)
    have inverse := congrArg (fun edge => (restriction.edgeEquiv.symm edge).val) mapped
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      ComponentRestrictionPort.edge] using inverse
  have direct := restriction.targetAtomBranchPresentation_source_direct original
  constructor
  · exact (inverseEdge presentation.bottomFirst).trans
      (congrArg source.incidence.portEdge direct.1)
  · exact (inverseEdge presentation.topSecond).trans
      (congrArg source.incidence.portEdge direct.2.2.2)

/-- The independently inherited original F.bottom0 is read from actual
free bottom0 for every output pair, not merely pairs in the reader image. -/
theorem recoverOriginalCutPair_free_bottom_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : (presentations F).bottomEdgeAtSlot 0 ∈ data.incidence.fixedEndEdges)
    (atom : (generalCutOutputData data wellFormed {F} true).incidence.Atom)
    (pair :
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} true).incidence) ×
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} false).incidence)) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let presentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations atom
    (recoverOriginalCutPair data wellFormed {F} d pair).1
        ((presentations F).bottomEdgeAtSlot 0) =
      pair.1.1 (presentation.bottomEdgeAtSlot 0) := by
  let hp := wellFormed.linePathWellFormed
  let ha := wellFormed.parentAcyclic
  let restriction := generalCutOutputRealization data wellFormed {F} true
  let originalAtom := (generalCutOutputAtomEquiv data wellFormed {F} true atom).val
  have originalAtom_eq : originalAtom = F :=
    Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wellFormed {F} true atom).property)
  let wholePresentations := generalCutOriginalBranchPresentationFamily hp ha {F} presentations
  let presentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations atom
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, originalFixed⟩
  let named := generalCutEdgeNaming hp ha {F}
    (Sum.inl (originalFixedUntouched hp {F} firstFixed))
  have originalForm : data.incidence.edgeForm firstFixed.val = .nonemptyEnd .fixed :=
    (data.incidence.mem_fixedEndEdges _).mp firstFixed.property
  have nonbond : data.incidence.edgeForm
      (data.incidence.portEdge (presentations F).bottomFirst) ≠ .bond := by
    change data.incidence.edgeForm firstFixed.val ≠ .bond
    rw [originalForm]
    simp
  have bottom_decode :
      (generalCutOutputEdgeEquiv data wellFormed {F} true
        (presentation.bottomEdgeAtSlot 0)).val = named := by
    have decoded := (target_boundary_edge_decode restriction
      (wholePresentations originalAtom)).1
    change (generalCutOutputEdgeEquiv data wellFormed {F} true
      (presentation.bottomEdgeAtSlot 0)).val =
        (generalCutRaw hp ha {F}).portEdge
          (presentations originalAtom).bottomFirst at decoded
    rw [originalAtom_eq] at decoded
    exact decoded.trans (generalCutRaw_inherited_portEdge hp ha {F}
      (presentations F).bottomFirst nonbond)
  have selected : originalEdgeInCut hp ha {F} firstFixed.val =
      generalCutOutputEdgeSumEquiv data wellFormed {F}
        (Sum.inl (presentation.bottomEdgeAtSlot 0)) := by
    rw [originalEdgeInCut_fixed, generalCutFixedEdgeEquiv_symm_original_val,
      generalCutOutputEdgeSumEquiv_inl]
    exact bottom_decode.symm
  change Sum.elim pair.1.1 pair.2.1
    ((generalCutOutputEdgeSumEquiv data wellFormed {F}).symm
      (originalEdgeInCut hp ha {F} firstFixed.val)) =
    pair.1.1 (presentation.bottomEdgeAtSlot 0)
  simp only [selected, Equiv.symm_apply_apply, Sum.elim_inl]

/-- The independently inherited original G.top1 is read from actual
fixed top1. The new G bond-copy endpoint imposes no condition here. -/
theorem recoverOriginalCutPair_fixed_top_one
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : (presentations G).topEdgeAtSlot 1 ∈ data.incidence.fixedEndEdges)
    (atom : (generalCutOutputData data wellFormed {F} false).incidence.Atom)
    (pair :
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} true).incidence) ×
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} false).incidence)) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let presentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations atom
    (recoverOriginalCutPair data wellFormed {F} d pair).1
        ((presentations G).topEdgeAtSlot 1) =
      pair.2.1 (presentation.topEdgeAtSlot 1) := by
  let hp := wellFormed.linePathWellFormed
  let ha := wellFormed.parentAcyclic
  let restriction := generalCutOutputRealization data wellFormed {F} false
  let originalAtom := (generalCutOutputAtomEquiv data wellFormed {F} false atom).val
  have originalAtom_eq : originalAtom = G := by
    have absent := of_decide_eq_false
      (generalCutOutputAtomEquiv data wellFormed {F} false atom).property
    rcases exhaustive originalAtom with first | second
    · exact False.elim (absent (Finset.mem_singleton.mpr first))
    · exact second
  let wholePresentations := generalCutOriginalBranchPresentationFamily hp ha {F} presentations
  let presentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations atom
  let secondFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot 1, originalFixed⟩
  let named := generalCutEdgeNaming hp ha {F}
    (Sum.inl (originalFixedUntouched hp {F} secondFixed))
  have originalForm : data.incidence.edgeForm secondFixed.val = .nonemptyEnd .fixed :=
    (data.incidence.mem_fixedEndEdges _).mp secondFixed.property
  have nonbond : data.incidence.edgeForm
      (data.incidence.portEdge (presentations G).topSecond) ≠ .bond := by
    change data.incidence.edgeForm secondFixed.val ≠ .bond
    rw [originalForm]
    simp
  have top_decode :
      (generalCutOutputEdgeEquiv data wellFormed {F} false
        (presentation.topEdgeAtSlot 1)).val = named := by
    have decoded := (target_boundary_edge_decode restriction
      (wholePresentations originalAtom)).2
    change (generalCutOutputEdgeEquiv data wellFormed {F} false
      (presentation.topEdgeAtSlot 1)).val =
        (generalCutRaw hp ha {F}).portEdge
          (presentations originalAtom).topSecond at decoded
    rw [originalAtom_eq] at decoded
    exact decoded.trans (generalCutRaw_inherited_portEdge hp ha {F}
      (presentations G).topSecond nonbond)
  have selected : originalEdgeInCut hp ha {F} secondFixed.val =
      generalCutOutputEdgeSumEquiv data wellFormed {F}
        (Sum.inr (presentation.topEdgeAtSlot 1)) := by
    rw [originalEdgeInCut_fixed, generalCutFixedEdgeEquiv_symm_original_val,
      generalCutOutputEdgeSumEquiv_inr]
    exact top_decode.symm
  change Sum.elim pair.1.1 pair.2.1
    ((generalCutOutputEdgeSumEquiv data wellFormed {F}).symm
      (originalEdgeInCut hp ha {F} secondFixed.val)) =
    pair.2.1 (presentation.topEdgeAtSlot 1)
  simp only [selected, Equiv.symm_apply_apply, Sum.elim_inr]

end

end Boltzmann.Molecule.OrientedRecoveredInheritedBoundary
