module

public import Boltzmann.Molecule.Definition812CutStarCoordinates
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance
public import Boltzmann.Molecule.Definition73PrintedVectorResidual

/-!
# Actual cut presentations and regular contact conditions

Locked source: arXiv:2408.07818v3, Definition 8.3(1), Definition 8.12(2)
and Proposition 8.14, printed pages 68--73. The paper interpretation is
the C-only cut. The existing whole-cut relining and standalone outputs
retain each original atom, port, edge phase and signed real clock.

This proves pointwise local residual/flux and regular-contact correspondence,
not equality of singular measures or ordered contact operators. It is not
the general O-segment surgery of Definition 8.3(2). No physical acceptance,
unrestricted Delta or full Proposition 8.14 closure is asserted.
See docs/CUT_CONTACT_CORRESPONDENCE_C541.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

noncomputable section

variable (M : RawIncidence) (selection : Finset M.Atom)

private theorem serialCopied {atom : M.Atom} {bottom top : M.Port}
    (serial : M.Definition73SerialPairAt atom bottom top) :
    (M.toyCutIncidence selection).Definition73SerialPairAt atom bottom top := by
  have raw : (M.toyCutRaw selection).SerialAt atom
      ((M.toyCutRaw selection).portEdge bottom) ((M.toyCutRaw selection).portEdge top) := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨owner, side⟩ := (M.mem_bottomPortsAt atom bottom).mp serial.1
      exact ((M.toyCutRaw selection).edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨bottom, owner, side, rfl⟩
    · obtain ⟨owner, side⟩ := (M.mem_topPortsAt atom top).mp serial.2.1
      exact ((M.toyCutRaw selection).edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨top, owner, side, rfl⟩
    · simp only [M.toyCutRaw_portEdge_original]
      exact serial.2.2
  exact ⟨serial.1, serial.2.1,
    (((M.toyCutRaw selection).toyCutReline_serialAt atom _ _).mpr raw).2.2⟩

/-- Transport the SAME four original ports and BOTH actual serial pairings
through the existing whole-cut construction and its genuine relining. -/
def toyCutAtomBranchPresentation {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    (M.toyCutIncidence selection).Definition73AtomBranchPresentation atom where
  bottomFirst := presentation.bottomFirst
  bottomSecond := presentation.bottomSecond
  topFirst := presentation.topFirst
  topSecond := presentation.topSecond
  bottomFirst_mem := presentation.bottomFirst_mem
  bottomSecond_mem := presentation.bottomSecond_mem
  topFirst_mem := presentation.topFirst_mem
  topSecond_mem := presentation.topSecond_mem
  bottomFirst_ne_second := presentation.bottomFirst_ne_second
  topFirst_ne_second := presentation.topFirst_ne_second
  first_serial := serialCopied M selection presentation.first_serial
  second_serial := serialCopied M selection presentation.second_serial
  bottom_exhaustive := presentation.bottom_exhaustive
  top_exhaustive := presentation.top_exhaustive

/-- On the actual edge-copy reader, both ordered phase pairs agree
pointwise, not merely after integration or up to an assumed alignment. -/
theorem toyCutAtomBranchPresentation_phasePairs {atom : M.Atom} {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (M.toyCutAtomBranchPresentation selection presentation).incomingPhasePair
        (M.toyCutAssociatedVariables selection d state).1 = presentation.incomingPhasePair state.1 ∧
      (M.toyCutAtomBranchPresentation selection presentation).outgoingPhasePair
        (M.toyCutAssociatedVariables selection d state).1 = presentation.outgoingPhasePair state.1 := by
  constructor <;>
    simp only [Definition73AtomBranchPresentation.incomingPhasePair,
      Definition73AtomBranchPresentation.outgoingPhasePair, toyCutAtomBranchPresentation,
      M.toyCutAssociatedVariables_port]

/-- The literal printed vector residual, including the C-position time
shear, is unchanged under the constructed cut presentation at EVERY state. -/
theorem toyCutAtomBranchPresentation_printedVectorResidual {atom : M.Atom} {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73PrintedVectorResidual ((M.toyCutIncidence selection).atomKind atom) epsilon
        ((M.toyCutAssociatedVariables selection d state).2 atom,
          (M.toyCutAtomBranchPresentation selection presentation).incomingPhasePair
            (M.toyCutAssociatedVariables selection d state).1)
        ((M.toyCutAtomBranchPresentation selection presentation).outgoingPhasePair
          (M.toyCutAssociatedVariables selection d state).1) =
      definition73PrintedVectorResidual (M.atomKind atom) epsilon
        (state.2 atom, presentation.incomingPhasePair state.1) (presentation.outgoingPhasePair state.1) := by
  have phases := M.toyCutAtomBranchPresentation_phasePairs selection presentation state
  rw [phases.1, phases.2]
  rfl

/-- The original negative-part incoming flux is exactly retained off and
on contact; no radial-flux identification is substituted for this factor. -/
theorem toyCutAtomBranchPresentation_incomingFlux {atom : M.Atom} {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73IncomingFlux epsilon
        ((M.toyCutAssociatedVariables selection d state).2 atom,
          (M.toyCutAtomBranchPresentation selection presentation).incomingPhasePair
            (M.toyCutAssociatedVariables selection d state).1) =
      definition73IncomingFlux epsilon (state.2 atom, presentation.incomingPhasePair state.1) := by
  rw [(M.toyCutAtomBranchPresentation_phasePairs selection presentation state).1]
  rfl

/-- The full strict incoming/contact-radius/serial-output predicate is
unchanged at each actual atom under the constructed cut presentation. -/
theorem toyCut_mem_regularContactStateSet_iff {atom : M.Atom} {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    M.toyCutAssociatedVariables selection d state ∈
        (M.toyCutAtomBranchPresentation selection presentation).definition73RegularContactStateSet epsilon ↔
      state ∈ presentation.definition73RegularContactStateSet epsilon := by
  have phases := M.toyCutAtomBranchPresentation_phasePairs selection presentation state
  simp only [Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq, phases.1, phases.2, M.toyCutAssociatedVariables_time]

/-- Independent genuine cut presentations give the SAME original local
contact condition. The target path certificate is constructed, not assumed. -/
theorem toyCut_mem_regularContactStateSet_iff_of_independentPresentation
    (hpath : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {atom : M.Atom} {d : ℕ}
    (original : M.Definition73AtomBranchPresentation atom)
    (target : (M.toyCutIncidence selection).Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    M.toyCutAssociatedVariables selection d state ∈ target.definition73RegularContactStateSet epsilon ↔
      state ∈ original.definition73RegularContactStateSet epsilon := by
  rw [Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
    (M.toyCutIncidence_linePathWellFormed selection hpath acyclic) target
    (M.toyCutAtomBranchPresentation selection original) epsilon]
  exact M.toyCut_mem_regularContactStateSet_iff selection original epsilon state

/-- The whole conjunction of actual atom contacts is equivalent for
independently chosen presentation families under the SAME whole-cut reader. -/
theorem toyCut_all_mem_regularContactStateSet_iff
    (hpath : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) {d : ℕ}
    (original : M.Definition73AtomBranchPresentationFamily)
    (target : (M.toyCutIncidence selection).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (∀ atom, M.toyCutAssociatedVariables selection d state ∈
      (target atom).definition73RegularContactStateSet epsilon) ↔
    (∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon) :=
  forall_congr' fun atom => M.toyCut_mem_regularContactStateSet_iff_of_independentPresentation
    selection hpath acyclic (original atom) (target atom) epsilon state

end
end Boltzmann.Molecule.RawIncidence
