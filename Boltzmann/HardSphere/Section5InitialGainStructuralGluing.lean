module

public import Boltzmann.HardSphere.Section15TerminalAnchoredRoots
public import Boltzmann.Molecule.InitialGainErrorRepresentative
public import Boltzmann.Molecule.InitialGainWeight

/-!
# The initial gains through the actual error splice

Use the existing structural engine on the same physical pieces. Its first
bottom-end embedding carries each gain exactly once and reflects every
ordinary initial link. This is the error-terminal counterpart of the
regular gain gluing, with no regularity requirement on the error terminal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine
open Classical Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)

/-- The selected first-piece gain ends on the original native structural output. -/
def structuralCandidateInitialGainSet
    (gain : InitialGainSet (sequence.pieces (equation588FirstPositiveLayer ell)).1.data) :
    InitialGainSet (equation588CandidateMoleculeData sequence) where
  ends := gain.ends.map
    ⟨equation588FirstPieceBottomEndToCandidateRaw sequence,
      equation588FirstPieceBottomEndToCandidateRaw_injective⟩
  lowestLayer _ := rfl
  startsAtOne edge belongs := by
    obtain ⟨old, _member, rfl⟩ := Finset.mem_map.mp belongs
    exact equation588FirstPieceBottomEndToCandidateRaw_startsAtOne sequence old
  unlinked edge belongs link incident := by
    obtain ⟨old, member, rfl⟩ := Finset.mem_map.mp belongs
    change equation588FirstPieceBottomEndToCandidateRaw sequence old ∈
      (equation588CandidateInitialLinkData sequence).linkEnds link at incident
    rw [equation588CandidateInitialLinkData_linkEnds, Sym2.mem_map] at incident
    obtain ⟨sourceEnd, atSource, sameImage⟩ := incident
    have same : sourceEnd = old :=
      equation588FirstPieceBottomEndToCandidateRaw_injective sameImage
    subst sourceEnd
    exact gain.unlinked old member
      (equation588CandidateRawLinkEquivFirstPieceLink sequence link) atSource

@[simp] theorem structuralCandidateInitialGainSet_card
    (gain : InitialGainSet (sequence.pieces (equation588FirstPositiveLayer ell)).1.data) :
    (structuralCandidateInitialGainSet sequence gain).ends.card = gain.ends.card :=
  Finset.card_map _

/-- The same terminal-anchored molecule and the transported original gain. -/
def structuralCandidateInitialGainMolecule
    (gain : InitialGainSet (sequence.pieces (equation588FirstPositiveLayer ell)).1.data) :
    InitialGainMolecule where
  molecule := sequence.terminalAnchoredCandidate
  gain := structuralCandidateInitialGainSet sequence gain

/-- Appending an error terminal does not consume another initial gain. -/
theorem structuralCandidateInitialGainSet_factor
    (gain : InitialGainSet (sequence.pieces (equation588FirstPositiveLayer ell)).1.data)
    (d : ℕ) (epsilon : ℝ) :
    (structuralCandidateInitialGainSet sequence gain).factor d epsilon = gain.factor d epsilon := by
  simp only [InitialGainSet.factor, structuralCandidateInitialGainSet_card]

end
end Boltzmann.HardSphere.Section15StructuralEngine
