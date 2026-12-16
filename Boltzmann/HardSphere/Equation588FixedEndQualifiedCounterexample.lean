module

public import Boltzmann.HardSphere.Equation588FixedEndLiteralForest
public import Boltzmann.HardSphere.Equation588AllRootSequenceInheritedKernel
public import Boltzmann.HardSphere.Equation588CandidateLayerCutFixedEndLoss
public import Boltzmann.Molecule.LayerCutLabeledMolecule

/-!
# Qualified fixed-end sequence and failure of ordinary-cut recovery

The explicit exact sequence and its literal empty initial forest produce a
genuine corrected source-exact F candidate. Its full inherited-label kernel
is derived because every source line is a root; its two-particle terminal
cap follows from the displayed strict Lambda condition and the actual
parameter equation. No label kernel, cap, forest, realization, qualifying
candidate, or fixed-end witness is supplied as an extra premise.

At every non-first selected piece a genuinely consumed fixed endpoint is
lost by the ordinary cut. The complete fixed-end carrier strictly shrinks,
so NO raw incidence isomorphism can recover that source piece, regardless
of its proposed carrier maps. This is a structural failure of this ordinary
cut as an inverse on the explicit representative domain. It does not refute
the weighted equation (5.88), assert a competing quotient interpretation,
or claim that the strict numerical Lambda conditions hold for all parameters.

Source: Definitions 3.1--3.3, pages 25--27; Definition 5.7, pages 40--42;
the literal forest in (5.71), page 54; (5.87)--(5.88), pages 57--58; and
the ordinary submolecule Definition 8.1(3), pages 67--68.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule SingleCollisionFixedEnd

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (hLambda : ∀ piece : PositiveCumulantLayerIndex ell.1,
  1 < parameters.Lambda piece.1)

include hLambda

/-- All actual source lines are roots, so the complete inherited-label
kernel follows from terminal occurrence coverage, without an extra premise. -/
theorem fixedEndExactSequence_inheritedLabelKernelExact :
    Equation588InheritedLabelKernelExact
      (fixedEndExactSequence parameters ell hLambda) :=
  equation588InheritedLabelKernelExact_of_allRoot
    (fixedEndExactSequence parameters ell hLambda) (fun _ _ => rfl)

/-- The actual parameter equation and strict terminal Lambda condition
force the literal two-label root set to lie within the terminal cap. -/
theorem fixedEndExactSequence_terminalCap :
    (Finset.Icc 1 2 : Finset ℕ).card ≤ parameters.A ell.1 := by
  have cap := hLambda (equation587TerminalPositiveLayer ell)
  change 1 < parameters.Lambda ell.1 at cap
  rw [parameters.Lambda_eq ell.1 (Finset.mem_Icc.mp ell.2).2] at cap
  have two : 2 ≤ parameters.A ell.1 := by
    by_contra notTwo
    have small : parameters.A ell.1 ≤ 1 := by omega
    have power := Nat.pow_le_pow_left small (10 * parameters.scaleDimension)
    simp only [one_pow] at power
    omega
  have card : (Finset.Icc 1 2 : Finset ℕ).card = 2 := by decide
  exact card.le.trans two

/-- The actual labeled candidate uses the SOURCE-DERIVED full kernel. -/
def fixedEndQualifiedCandidate : LabeledMolecule :=
  equation588CandidateLabeledMolecule
    (fixedEndExactSequence parameters ell hLambda)
    (fixedEndExactSequence_inheritedLabelKernelExact parameters ell hLambda)

/-- Every corrected source-exact F clause holds for this actual candidate,
using the actual literal forest factor and the derived numerical cap. -/
theorem fixedEndQualifiedCandidate_exactF :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
      (fixedEndQualifiedCandidate parameters ell hLambda) :=
  equation588Candidate_exactIsFRepresentative_of_literalInitialForest
    (fixedEndExactSequence parameters ell hLambda)
    (fixedEndExactSequence_inheritedLabelKernelExact parameters ell hLambda)
    (fixedEndExactSequence_terminalCap parameters ell hLambda)
    (fixedEndExactSequence_initialForest parameters ell hLambda)
    (fixedEndExactSequence_initialForest_realizes parameters ell hLambda)

/-- A genuine element of the corrected F fiber at the literal roots {1,2};
this supplies an element, not a finiteness or enumeration claim. -/
def fixedEndCandidateSourceExactFRootFiber :
    Proposition325SourceExactFRootFiber parameters ell (Finset.Icc 1 2) :=
  equation588CandidateSourceExactFRootFiberOfLiteralInitialForest
    (fixedEndExactSequence parameters ell hLambda)
    (fixedEndExactSequence_inheritedLabelKernelExact parameters ell hLambda)
    (fixedEndExactSequence_terminalCap parameters ell hLambda)
    (fixedEndExactSequence_initialForest parameters ell hLambda)
    (fixedEndExactSequence_initialForest_realizes parameters ell hLambda)

/-- Despite the genuine candidate qualification and literal source forest,
its ordinary cut cannot be raw-isomorphic to the selected non-first piece.
The exclusion applies to EVERY proposed raw carrier map. -/
theorem fixedEndQualifiedCandidate_cut_no_rawIso
    (current next : PositiveCumulantLayerIndex ell.1)
    (adjacent : current.1 + 1 = next.1) :
    ¬ Nonempty (RawIncidenceIso
      ((fixedEndQualifiedCandidate parameters ell hLambda).layerCut
        (equation588CandidatePieceLayer next)).data.incidence
      (singleCollisionFixedBottomMolecule next.1).data.incidence) :=
  equation588CandidateLayerCut_no_rawIso_of_fixed_consumed
    (fixedEndExactSequence parameters ell hLambda) next _
    (fixedEndExactSequence_firstBottom_consumed parameters ell hLambda
      current next adjacent)
    (singleCollisionFixedBottomFirstLine_bottomForm next.1)

/-- When there are at least two pieces, layer two is an explicit failed
ordinary-cut recovery of the fully qualified actual candidate. -/
theorem fixedEndQualifiedCandidate_exists_cut_no_rawIso
    (atLeastTwo : 2 ≤ ell.1) :
    ∃ piece : PositiveCumulantLayerIndex ell.1,
      ¬ Nonempty (RawIncidenceIso
        ((fixedEndQualifiedCandidate parameters ell hLambda).layerCut
          (equation588CandidatePieceLayer piece)).data.incidence
        (singleCollisionFixedBottomMolecule piece.1).data.incidence) := by
  let second : PositiveCumulantLayerIndex ell.1 :=
    ⟨2, Finset.mem_Icc.mpr ⟨by omega, atLeastTwo⟩⟩
  exact ⟨second, fixedEndQualifiedCandidate_cut_no_rawIso parameters ell hLambda
    (equation588FirstPositiveLayer ell) second rfl⟩

end

end Boltzmann.HardSphere
