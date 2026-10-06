module

public import Boltzmann.HardSphere.Equation588CandidateLabeledMolecule
public import Boltzmann.Molecule.InitialGainWeight

/-!
# Initial gains in the actual equation-(5.88) gluing

The native candidate already embeds every first-piece bottom end injectively.
Transport the selected gain ends along that map. The existing endpoint formula
reflects link incidence, so the image gains remain unlinked. Their exact labels,
cardinality and one initial weight are preserved throughout the full gluing.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)

/-- Transport the first-piece gains to their actual native bottom ends. -/
def equation588CandidateInitialGainSet
    (gain : InitialGainSet
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data) :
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

@[simp] theorem equation588CandidateInitialGainSet_card
    (gain : InitialGainSet
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data) :
    (equation588CandidateInitialGainSet sequence gain).ends.card = gain.ends.card :=
  Finset.card_map _

/-- Gain transport preserves the literal initial particle labels. -/
theorem equation588CandidateInitialGainSet_labels
    (hkernel : Equation588InheritedLabelKernelExact sequence)
    (gain : InitialGainSet
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data) :
    (equation588CandidateInitialGainSet sequence gain).labelSet
        (equation588CandidateLabeledMolecule sequence hkernel) =
      gain.labelSet (sequence.pieces (equation588FirstPositiveLayer ell)).1 := by
  have names (edge :
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.BottomEnd) :
      (equation588CandidateLabeledMolecule sequence hkernel).labels
          ((equation588CandidateRawIncidence sequence).lineOfEdge
            (equation588FirstPieceBottomEndToCandidateRaw sequence edge).1) =
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.labels
          ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.lineOfEdge edge.1) := by
    change equation588CandidateLineLabeling sequence hkernel
        ((equation588CandidateRawIncidence sequence).lineOfEdge
          (equation588FirstPieceBottomEndToCandidateRaw sequence edge).1) = _
    rw [equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge]
    exact equation588CandidateLineLabeling_mk sequence hkernel
      ⟨equation588FirstPositiveLayer ell,
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.lineOfEdge edge.1⟩
  ext label
  constructor
  · intro member
    obtain ⟨edge, selected, naming⟩ := Finset.mem_image.mp member
    obtain ⟨old, kept, rfl⟩ := Finset.mem_map.mp selected
    exact Finset.mem_image.mpr ⟨old, kept, (names old).symm.trans naming⟩
  · intro member
    obtain ⟨old, kept, naming⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨equation588FirstPieceBottomEndToCandidateRaw sequence old,
      Finset.mem_map.mpr ⟨old, kept, rfl⟩, (names old).trans naming⟩

/-- The complete native molecule carries the transported gain decoration. -/
def equation588CandidateInitialGainMolecule
    (hkernel : Equation588InheritedLabelKernelExact sequence)
    (gain : InitialGainSet
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data) :
    InitialGainMolecule where
  molecule := equation588CandidateLabeledMolecule sequence hkernel
  gain := equation588CandidateInitialGainSet sequence gain

/-- No new epsilon factor is spent when adding later layers. -/
theorem equation588CandidateInitialGainSet_factor
    (gain : InitialGainSet
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data)
    (d : ℕ) (epsilon : ℝ) :
    (equation588CandidateInitialGainSet sequence gain).factor d epsilon =
      gain.factor d epsilon := by
  simp only [InitialGainSet.factor, equation588CandidateInitialGainSet_card]

end
end Boltzmann.HardSphere
