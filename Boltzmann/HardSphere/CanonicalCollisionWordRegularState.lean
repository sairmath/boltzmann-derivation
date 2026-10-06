module

public import Boltzmann.HardSphere.CanonicalCollisionWordEdgePhases
public import Boltzmann.Molecule.PhysicalCollisionWordAtomPresentation
public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# The actual collision word has a genuine regular-contact state

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.9 and
Definition 7.3(1)--(2), equation (7.3), and Remark 7.4(1), printed
pages 27--28 and 64. The all-edge phase function is the already constructed
actual gap-phase assignment. Each atom's real clock is its SAME original
strict-past collision time. The four-port family retains the input pair's
orientation and literal serial slots.

Every atom satisfies the EXISTING regular-contact state set: strict incoming
sign, actual radius epsilon, and the original serial C output. Contact and
output are derived from the actual certificate and exact port readers, not
assumed as an alignment or support premise.

The completed source represented by these strict-past data is intended to
be historyFreeContinuation of the incoming closed history. A collision at
zero is included when strictly before the query; a collision at the query
is not executed. No unrestricted-future assembled equality, associated
domain layer condition, maximal-piece bijection or reduction is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

noncomputable section

namespace Boltzmann.Molecule

/-- The literal event presentation, transported only along its proved
atom-name inverse equation to give a family on EVERY actual raw atom. -/
def physicalCollisionWordAtomBranchPresentationFamily {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2}) :
    (physicalCollisionWordRawIncidence word).Definition73AtomBranchPresentationFamily := by
  intro atom
  exact (physicalCollisionWordAtomEquivIdentity word).apply_symm_apply atom ▸
    physicalCollisionWordAtomBranchPresentation word
      ((physicalCollisionWordAtomEquivIdentity word).symm atom)

/-- The family recovers exactly the original four-port presentation at
each named event; no new serial-pair choice is made. -/
theorem physicalCollisionWordAtomBranchPresentationFamily_naming {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (event : Fin word.length) :
    physicalCollisionWordAtomBranchPresentationFamily word
        (physicalCollisionWordAtomEquivIdentity word event) =
      physicalCollisionWordAtomBranchPresentation word event := by
  unfold physicalCollisionWordAtomBranchPresentationFamily
  rfl

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- Literal original edge phases and actual real event clocks on the
constructed raw incidence. No geometric condition is an input field. -/
def strictPastCollisionWordAssociatedState : Definition73AllEdgeRealAssociatedVariables d
    (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) :=
  (certificate.strictPastCollisionWordEdgePhases regular,
    fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ))

/-- The named atom reads the SAME original strict-past time, in real coordinates. -/
theorem strictPastCollisionWordAssociatedState_time_naming
    (event : Fin regular.strictPastCollisionOrderedPairs.length) :
    (certificate.strictPastCollisionWordAssociatedState regular).2
        (physicalCollisionWordAtomEquivIdentity regular.strictPastCollisionOrderedPairs event) =
      (regular.strictPastCollisionTime
        (Fin.cast regular.strictPastCollisionOrderedPairs_length event) : ℝ) := by
  simp only [strictPastCollisionWordAssociatedState,
    RegularTrajectoryOn.strictPastCollisionWordAtomTime, Equiv.symm_apply_apply]

/-- The constructed state satisfies the original strict contact and serial
C equations at each SAME original event, with no supplied phase alignment. -/
theorem strictPastCollisionWordAssociatedState_mem_regularContactStateSet
    (event : Fin regular.strictPastCollisionOrderedPairs.length) :
    certificate.strictPastCollisionWordAssociatedState regular ∈
      (physicalCollisionWordAtomBranchPresentation
        regular.strictPastCollisionOrderedPairs event).definition73RegularContactStateSet epsilon := by
  let labels := regular.strictPastCollisionWordLineLabeling
  let index := Fin.cast regular.strictPastCollisionOrderedPairs_length event
  let pair := regular.strictPastCollisionLinePair (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) labels index
  let incoming := certificate.strictPastIncomingLinePhases (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) labels regular index
  let outgoing := certificate.strictPastOutgoingLinePhases (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) labels regular index
  have firstLine : physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs
      (physicalCollisionWordParticipant regular.strictPastCollisionOrderedPairs event false) = pair.1.1 := by
    apply labels.injective
    rw [regular.strictPastCollisionWordLineLabeling_naming,
      regular.strictPastCollisionLinePair_first_label]
    change (regular.strictPastCollisionOrderedPairs.get event).1.1 =
      (regular.strictPastCollisionOrderedPair index).1.1
    rw [regular.strictPastCollisionOrderedPairs_get]
  have secondLine : physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs
      (physicalCollisionWordParticipant regular.strictPastCollisionOrderedPairs event true) = pair.1.2 := by
    apply labels.injective
    rw [regular.strictPastCollisionWordLineLabeling_naming,
      regular.strictPastCollisionLinePair_second_label]
    change (regular.strictPastCollisionOrderedPairs.get event).1.2 =
      (regular.strictPastCollisionOrderedPair index).1.2
    rw [regular.strictPastCollisionOrderedPairs_get]
  have incomingPair :
      (physicalCollisionWordAtomBranchPresentation regular.strictPastCollisionOrderedPairs event).incomingPhasePair
          (certificate.strictPastCollisionWordAssociatedState regular).1 =
        (incoming pair.1.1, incoming pair.1.2) := by
    change (certificate.strictPastCollisionWordEdgePhases regular
        ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).portEdge
          (physicalCollisionWordPortEquivIdentity regular.strictPastCollisionOrderedPairs
            (event, false, .bottom))),
      certificate.strictPastCollisionWordEdgePhases regular
        ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).portEdge
          (physicalCollisionWordPortEquivIdentity regular.strictPastCollisionOrderedPairs
            (event, true, .bottom)))) = _
    rw [certificate.strictPastCollisionWordEdgePhases_bottom_port regular event false,
      certificate.strictPastCollisionWordEdgePhases_bottom_port regular event true,
      firstLine, secondLine]
    rfl
  have outgoingPair :
      (physicalCollisionWordAtomBranchPresentation regular.strictPastCollisionOrderedPairs event).outgoingPhasePair
          (certificate.strictPastCollisionWordAssociatedState regular).1 =
        (outgoing pair.1.1, outgoing pair.1.2) := by
    change (certificate.strictPastCollisionWordEdgePhases regular
        ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).portEdge
          (physicalCollisionWordPortEquivIdentity regular.strictPastCollisionOrderedPairs
            (event, false, .top))),
      certificate.strictPastCollisionWordEdgePhases regular
        ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).portEdge
          (physicalCollisionWordPortEquivIdentity regular.strictPastCollisionOrderedPairs
            (event, true, .top)))) = _
    rw [certificate.strictPastCollisionWordEdgePhases_top_port regular event false,
      certificate.strictPastCollisionWordEdgePhases_top_port regular event true,
      firstLine, secondLine]
    rfl
  have update := certificate.strictPastLinePhases_actualUpdate (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) labels regular index
  have source : (incoming pair.1.1, incoming pair.1.2) ∈
      definition73StrictIncomingContactDomain epsilon := update.1
  have selected : definition73ActualCollisionContactTime epsilon
      (incoming pair.1.1, incoming pair.1.2) =
        (regular.strictPastCollisionTime index : ℝ) := update.2.1
  have contact := definition73ActualCollisionContactTime_spec epsilon source
  rw [selected] at contact
  have serial : (outgoing pair.1.1, outgoing pair.1.2) =
      definition73SerialOutput .C epsilon
        ((regular.strictPastCollisionTime index : ℝ), (incoming pair.1.1, incoming pair.1.2)) := by
    have actualPair := congrArg Prod.fst
      (definition73ActualTwoLineCollisionMap_chart epsilon pair.1.1 pair.1.2 pair.2 incoming)
    simp only [definition73TwoLinePhaseMeasurableEquiv_apply] at actualPair
    calc
      _ = definition73ActualCollisionMap epsilon (incoming pair.1.1, incoming pair.1.2) := actualPair
      _ = _ := by rw [definition73ActualCollisionMap, selected]
  unfold RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet
  simp only [Set.mem_ofPred_eq]
  rw [incomingPair, outgoingPair, certificate.strictPastCollisionWordAssociatedState_time_naming regular]
  exact ⟨contact.1, contact.2, serial⟩

/-- Every actual atom of the constructed raw incidence is regular for
the derived full presentation family and the single literal all-edge state. -/
theorem strictPastCollisionWordAssociatedState_all_mem_regularContactStateSet
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Atom) :
    certificate.strictPastCollisionWordAssociatedState regular ∈
      (physicalCollisionWordAtomBranchPresentationFamily regular.strictPastCollisionOrderedPairs
        atom).definition73RegularContactStateSet epsilon := by
  obtain ⟨event, rfl⟩ :=
    (physicalCollisionWordAtomEquivIdentity regular.strictPastCollisionOrderedPairs).surjective atom
  rw [physicalCollisionWordAtomBranchPresentationFamily_naming]
  exact certificate.strictPastCollisionWordAssociatedState_mem_regularContactStateSet regular event

end Boltzmann.HardSphere.ModifiedDynamicsCertificate

end
