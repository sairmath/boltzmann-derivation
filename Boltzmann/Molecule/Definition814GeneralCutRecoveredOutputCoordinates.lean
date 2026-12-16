module

public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery
public import Boltzmann.Molecule.Definition812GeneralCutOutputVolume

/-!
# Original retained coordinates recovered from arbitrary actual output pairs

Locked arXiv:2408.07818v3, Definition 8.12
and Proposition 9.3(1), printed pages 71--74 and 78--79.

For ANY pair of actual free/fixed raw output states, complete original
recovery reads each original atom clock from the SAME actual output atom.
It also reads every original integrated star coordinate from the SAME
actual output star, using the existing literal original-star equivalence.
Empty star edges and arbitrary signed times are included.

These coordinate identities require neither membership in the original
reader image nor agreement of new fixed copies with their free anchors.
They do NOT assert that reading the recovered original state reproduces
every arbitrary output FIXED coordinate. No source, contact, AE, dimension,
radius, orientation, fullness or nonempty-carrier hypothesis is introduced.
Original inherited fixed-end readbacks are deliberately separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutRecoveredOutputCoordinates

open GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutPhaseEmbedding
open RawIncidence.OvSegment.GeneralCutStarData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) {d : ℕ}

local notation "Free" => MoleculeData.incidence
  (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence
  (generalCutOutputData data wellFormed selection false)
local notation "Pair" => (Definition73AllEdgeRealAssociatedVariables d (Free)) ×
  (Definition73AllEdgeRealAssociatedVariables d (Fixed))

/-- Every free-output clock is recovered at its actual original atom,
for arbitrary output pairs and without a contact or image condition. -/
theorem recoverOriginalCutPair_free_time
    (pair : Pair) (atom : (Free).Atom) :
    (recoverOriginalCutPair data wellFormed selection d pair).2
        (generalCutOutputAtomEquiv data wellFormed selection true atom).val =
      pair.1.2 atom := by
  change Sum.elim pair.1.2 pair.2.2
    ((generalCutOutputAtomSumEquiv data wellFormed selection).symm
      (generalCutOutputAtomEquiv data wellFormed selection true atom).val) = pair.1.2 atom
  rw [← generalCutOutputAtomSumEquiv_inl data wellFormed selection atom]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl]

/-- Every fixed-output clock is recovered at its actual original atom.
Negative local times remain negative; no time convention is altered. -/
theorem recoverOriginalCutPair_fixed_time
    (pair : Pair) (atom : (Fixed).Atom) :
    (recoverOriginalCutPair data wellFormed selection d pair).2
        (generalCutOutputAtomEquiv data wellFormed selection false atom).val =
      pair.2.2 atom := by
  change Sum.elim pair.1.2 pair.2.2
    ((generalCutOutputAtomSumEquiv data wellFormed selection).symm
      (generalCutOutputAtomEquiv data wellFormed selection false atom).val) = pair.2.2 atom
  rw [← generalCutOutputAtomSumEquiv_inr data wellFormed selection atom]
  simp only [Equiv.symm_apply_apply, Sum.elim_inr]

/-- Every actual free STAR phase is retained at its exact original star
label. This includes empty edges and does not constrain new fixed copies. -/
theorem recoverOriginalCutPair_free_star
    (pair : Pair) (edge : Definition73StarEdge (Free)) :
    (recoverOriginalCutPair data wellFormed selection d pair).1
        (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inl edge)).val =
      pair.1.1 edge.val := by
  let cutStar := generalCutOutputStarSumEquiv data wellFormed selection (Sum.inl edge)
  have inverse :
      (generalCutStarEdgeEquiv wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection).symm
        (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inl edge)) =
      cutStar :=
    (generalCutStarEdgeEquiv wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection).symm_apply_apply cutStar
  have selected :
      originalEdgeInCut wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inl edge)).val =
      generalCutOutputEdgeSumEquiv data wellFormed selection (Sum.inl edge.val) := by
    rw [originalEdgeInCut_star, inverse]
    exact (generalCutOutputStarSumEquiv_inl_val data wellFormed selection edge).trans
      (generalCutOutputEdgeSumEquiv_inl data wellFormed selection edge.val).symm
  change Sum.elim pair.1.1 pair.2.1
    ((generalCutOutputEdgeSumEquiv data wellFormed selection).symm
      (originalEdgeInCut wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inl edge)).val)) =
      pair.1.1 edge.val
  simp only [selected, Equiv.symm_apply_apply, Sum.elim_inl]

/-- Every actual fixed-output STAR phase is likewise retained at its
original star label. Membership in the fixed output does not turn an
integrated edge into a supplied fixed-end parameter. -/
theorem recoverOriginalCutPair_fixed_star
    (pair : Pair) (edge : Definition73StarEdge (Fixed)) :
    (recoverOriginalCutPair data wellFormed selection d pair).1
        (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inr edge)).val =
      pair.2.1 edge.val := by
  let cutStar := generalCutOutputStarSumEquiv data wellFormed selection (Sum.inr edge)
  have inverse :
      (generalCutStarEdgeEquiv wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection).symm
        (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inr edge)) =
      cutStar :=
    (generalCutStarEdgeEquiv wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection).symm_apply_apply cutStar
  have selected :
      originalEdgeInCut wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inr edge)).val =
      generalCutOutputEdgeSumEquiv data wellFormed selection (Sum.inr edge.val) := by
    rw [originalEdgeInCut_star, inverse]
    exact (generalCutOutputStarSumEquiv_inr_val data wellFormed selection edge).trans
      (generalCutOutputEdgeSumEquiv_inr data wellFormed selection edge.val).symm
  change Sum.elim pair.1.1 pair.2.1
    ((generalCutOutputEdgeSumEquiv data wellFormed selection).symm
      (originalEdgeInCut wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inr edge)).val)) =
      pair.2.1 edge.val
  simp only [selected, Equiv.symm_apply_apply, Sum.elim_inr]

end

end Boltzmann.Molecule.GeneralCutRecoveredOutputCoordinates
