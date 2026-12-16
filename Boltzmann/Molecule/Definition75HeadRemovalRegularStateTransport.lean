module

public import Boltzmann.Molecule.Definition75SmallestAtomRetainedKernelBridge
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# Original-kind regular states after canonical smallest-atom removal

Locked source: arXiv:2408.07818v3, Definition 7.3(2), equations
(7.3)--(7.4), Remark 7.4 and Proposition 7.5 proof part 3,
printed pages 64--67, especially the retained variables in (7.14).
The existing canonical target reads the original upper-representative
phases and literal retained real atom clocks. Every retained atom keeps
its ORIGINAL C/O kind. Its genuine target presentation pulls back to the
actual four original ports with their actual serial partners.

The first theorem compares the complete pointwise regular-contact
conditions through these exact readers, not through a kernel mass or
support argument. The second uses genuine presentation invariance to
derive regularity for every independently chosen target family from any
original family. No source regularity after retagging a C-head to O is
asserted or used. The excluded lower head edges have no retained ports;
the existing smallest-head readers therefore require no O-phase descent.

All real diameters, natural dimensions, original phase/time carriers,
empty lines and an atom-free target remain literal. The existing removal
input retains source well-formedness, fullness and zero schedule index.
No target regularity, presentation alignment, chronology, positive
diameter, dimension bound or target reduction is an extra premise.

For a later actual target assembly, whole strict D and clock injectivity
already follow from ODeletion.definition73RealAtomTimesTransport_mem_realAssociatedTimeDomain
and ODeletion.injective_definition73RealAtomTimesTransport in
Definition73ODeletionTimeDomain. These kind-neutral results apply to the
retagged structural source using the exact retained clock reader; they
do not need an O-head regularity premise. No duplicate time API is added.
The layer origin is unchanged, not reset to the head time. Whole D is
not a total chronological sector. This does not identify prescribed
physical dynamics or prove the physical regular-extension event identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition75SmallestAtomRemovalInput

open Classical Set RawIncidence.Definition73AtomBranchPresentation

noncomputable section

variable {source : MoleculeData} {d : ℕ}
  (input : Definition75SmallestAtomRemovalInput source)

/-- At each actual retained atom, the target regular-contact condition is
exactly that of its genuine ORIGINAL-source pullback presentation. This
pointwise equivalence needs no regularity premise at the removed head. -/
theorem mem_regularContactStateSet_retainedAssociatedVariablesTransport_iff
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    input.retainedAssociatedVariablesTransport state ∈
        presentation.definition73RegularContactStateSet epsilon ↔
      state ∈
        (input.pullbackDefinition73AtomBranchPresentation presentation).definition73RegularContactStateSet
          epsilon := by
  have incoming :
      presentation.incomingPhasePair (input.retainedAssociatedVariablesTransport state).1 =
        (input.pullbackDefinition73AtomBranchPresentation presentation).incomingPhasePair
          state.1 :=
    input.incomingPhasePair_eq_pullback state.1 presentation
  have outgoing :
      presentation.outgoingPhasePair (input.retainedAssociatedVariablesTransport state).1 =
        (input.pullbackDefinition73AtomBranchPresentation presentation).outgoingPhasePair
          state.1 :=
    input.outgoingPhasePair_eq_pullback state.1 presentation
  simp only [definition73RegularContactStateSet, Set.mem_ofPred_eq, incoming, outgoing,
    input.retainedAssociatedVariablesTransport_time, input.retainedTarget_atomKind]

/-- Complete ORIGINAL-kind source regularity yields target regularity for
every genuine target presentation family, without assuming branch-order
alignment or regularity of the kind-retagged source. -/
theorem all_mem_regularContactStateSet_retainedAssociatedVariablesTransport
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon) :
    ∀ targetPresentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily,
      ∀ atom, input.retainedAssociatedVariablesTransport state ∈
        (targetPresentations atom).definition73RegularContactStateSet epsilon := by
  intro targetPresentations atom
  apply (input.mem_regularContactStateSet_retainedAssociatedVariablesTransport_iff
    epsilon state (targetPresentations atom)).mpr
  rw [← definition73RegularContactStateSet_eq_of_presentation
    input.wellFormed.linePathWellFormed
    (sourcePresentations (input.retainedAtomEquiv.symm atom).1)
    (input.pullbackDefinition73AtomBranchPresentation (targetPresentations atom)) epsilon]
  exact hregular _

end

end Boltzmann.Molecule.Definition75SmallestAtomRemovalInput
