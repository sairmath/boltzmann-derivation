module

public import Boltzmann.Molecule.Definition73RegularContactSupport
public import Boltzmann.Molecule.Definition73LocalSwapCovariance

/-!
# The literal regular-contact state set is presentation independent

Locked source: arXiv:2408.07818v3, Definition 7.3(2), equations
(7.3)--(7.4), and Remark 7.4, printed pages 64--65. The two bottom
branches may be interchanged only together with their actual serial top
partners. Original line-path uniqueness proves that these are the only
two possibilities for genuine branch presentations.

Under that simultaneous swap both relative vectors change sign. The
strict incoming time set and contact radius are unchanged, while the
actual C/O serial output swaps in exactly the same way as the outgoing
reader. Thus the existing literal regular-contact set itself is equal,
without deriving a pointwise condition from a measure identity.

All dimensions, real diameters and all-edge/real-time states are retained.
No chronology, positivity, physical dynamics, grazing-nullity or global
Delta statement is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomBranchPresentation

open Classical Set

noncomputable section

variable {M : RawIncidence} {atom : M.Atom} {d : ℕ}

/-- Any two genuine presentations of one original atom define the same
strict regular-contact state set on the literal all-edge/time carrier. -/
theorem definition73RegularContactStateSet_eq_of_presentation
    (hpath : M.LinePathWellFormed)
    (first second : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ) :
    first.definition73RegularContactStateSet (d := d) epsilon =
      second.definition73RegularContactStateSet epsilon := by
  ext state
  rcases direct_or_simultaneouslySwapped hpath first second with direct | swapped
  · simp only [definition73RegularContactStateSet, Set.mem_ofPred_eq,
      incomingPhasePair_eq_of_direct direct state.1,
      outgoingPhasePair_eq_of_direct direct state.1]
  · let incoming := second.incomingPhasePair state.1
    have hx : incoming.2.1 - incoming.1.1 = -(incoming.1.1 - incoming.2.1) := by
      module
    have hu : incoming.2.2 - incoming.1.2 = -(incoming.1.2 - incoming.2.2) := by
      module
    have separation :
        incoming.2.1 - incoming.1.1 + state.2 atom • (incoming.2.2 - incoming.1.2) =
          -(incoming.1.1 - incoming.2.1 + state.2 atom • (incoming.1.2 - incoming.2.2)) := by
      module
    simp only [definition73RegularContactStateSet, Set.mem_ofPred_eq]
    rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped state.1,
      outgoingPhasePair_eq_swap_of_simultaneouslySwapped swapped state.1,
      definition73SerialOutput_branchSwap (M.atomKind atom) epsilon
        (state.2 atom, second.incomingPhasePair state.1)]
    change
      (state.2 atom ∈ definition73IncomingTimes
          (incoming.2.1 - incoming.1.1) (incoming.2.2 - incoming.1.2) ∧
        ‖incoming.2.1 - incoming.1.1 + state.2 atom • (incoming.2.2 - incoming.1.2)‖ =
          epsilon ∧
        Prod.swap (second.outgoingPhasePair state.1) =
          Prod.swap (definition73SerialOutput (M.atomKind atom) epsilon (state.2 atom, incoming))) ↔
      state.2 atom ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
        ‖incoming.1.1 - incoming.2.1 + state.2 atom • (incoming.1.2 - incoming.2.2)‖ =
          epsilon ∧
        second.outgoingPhasePair state.1 =
          definition73SerialOutput (M.atomKind atom) epsilon (state.2 atom, incoming)
    rw [separation, norm_neg, hx, hu, definition73IncomingTimes_neg_neg]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ Prod.swap_injective.eq_iff

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomBranchPresentation
