module

public import Boltzmann.HardSphere.Equation588CoherentLabelFreshening
public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv

/-!
# Explicit freshening equivalences for full pushout and implemented lines

Source: the adjacent-interface identification before equation (5.88),
printed pages 57--58, of the locked arXiv:2408.07818v3 paper.

The existing explicit tagged-line equivalence and generated-interface
closure equivalence descend to a complete pushout-line equivalence.
Both quotient constructor laws and the actual fresh-label law are retained.
Old literal labels agree only on the prescribed classes; arbitrary old
labels are not claimed preserved.

Transport to implemented raw line identities crosses both registered
quotient-to-Identity equivalences. Both identity and fixed-piece projection
laws are explicit. This prevents a silent identification of dependent
carriers or finite enumerations. The required-label kernel remains a
hypothesis. A line equivalence alone is not a merged molecule isomorphism,
root-fiber enumeration, source-class coherence theorem, or (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The explicit tagged-line equivalence and exact interface closure bridge
induce an equivalence of the full fresh and original pushout line carriers.
This is not an equality of arbitrary natural labels or molecule classes. -/
def equation588FreshPushoutLineEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588PushoutLine (equation588FreshSequence sequence hkernel) ≃
      Equation588PushoutLine sequence :=
  Quotient.congr (equation588FreshTaggedLineEquiv sequence hkernel)
    (equation588FreshTaggedLineEqvGen_iff sequence hkernel)

@[simp] theorem equation588FreshPushoutLineEquiv_mk
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : Equation588TaggedLine (equation588FreshSequence sequence hkernel)) :
    equation588FreshPushoutLineEquiv sequence hkernel
        (equation588PushoutLineMk (equation588FreshSequence sequence hkernel) line) =
      equation588PushoutLineMk sequence
        (equation588FreshTaggedLineEquiv sequence hkernel line) := rfl

@[simp] theorem equation588FreshPushoutLineEquiv_symm_mk
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : Equation588TaggedLine sequence) :
    (equation588FreshPushoutLineEquiv sequence hkernel).symm
        (equation588PushoutLineMk sequence line) =
      equation588PushoutLineMk (equation588FreshSequence sequence hkernel)
        ((equation588FreshTaggedLineEquiv sequence hkernel).symm line) := rfl

/-- The actual fresh label is the chosen fresh embedding of the original
pushout class.  The old arbitrary labeling is not asserted preserved. -/
theorem equation588FreshPushoutLineLabel_eq_freshPushoutLabel
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : Equation588PushoutLine (equation588FreshSequence sequence hkernel)) :
    equation588PushoutLineLabel (equation588FreshSequence sequence hkernel) line =
      equation588FreshPushoutLabel sequence
        (equation588FreshPushoutLineEquiv sequence hkernel line) := by
  refine Quotient.inductionOn line ?_
  intro tagged
  exact equation588FreshTaggedLineLabel sequence hkernel tagged

/-- Literal labels agree only on the prescribed original pushout classes,
as guaranteed by the existing freshening construction. -/
theorem equation588FreshPushoutLineLabel_eq_old_of_required
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : Equation588PushoutLine (equation588FreshSequence sequence hkernel))
    (hrequired : Equation588RequiredPushoutClass sequence
      (equation588FreshPushoutLineEquiv sequence hkernel line)) :
    equation588PushoutLineLabel (equation588FreshSequence sequence hkernel) line =
      equation588PushoutLineLabel sequence
        (equation588FreshPushoutLineEquiv sequence hkernel line) := by
  rw [equation588FreshPushoutLineLabel_eq_freshPushoutLabel]
  classical
  rw [equation588FreshPushoutLabel, ite_eq_left hrequired]

/-- Transport between the actual implemented raw line identities crosses
both registered quotient-to-Identity equivalences.  No equality of their
finite enumerations is assumed. -/
def equation588FreshCandidateRawLineEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    (equation588CandidateRawIncidence
        (equation588FreshSequence sequence hkernel)).Line ≃
      (equation588CandidateRawIncidence sequence).Line :=
  (equation588PushoutLineEquivIdentity
    (equation588FreshSequence sequence hkernel)).symm.trans
      ((equation588FreshPushoutLineEquiv sequence hkernel).trans
        (equation588PushoutLineEquivIdentity sequence))

@[simp] theorem equation588FreshCandidateRawLineEquiv_identity
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : Equation588PushoutLine (equation588FreshSequence sequence hkernel)) :
    equation588FreshCandidateRawLineEquiv sequence hkernel
        (equation588PushoutLineEquivIdentity
          (equation588FreshSequence sequence hkernel) line) =
      equation588PushoutLineEquivIdentity sequence
        (equation588FreshPushoutLineEquiv sequence hkernel line) := by
  change equation588PushoutLineEquivIdentity sequence
    (equation588FreshPushoutLineEquiv sequence hkernel
      ((equation588PushoutLineEquivIdentity
        (equation588FreshSequence sequence hkernel)).symm
          (equation588PushoutLineEquivIdentity
            (equation588FreshSequence sequence hkernel) line))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem equation588FreshCandidateRawLineEquiv_symm_identity
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : Equation588PushoutLine sequence) :
    (equation588FreshCandidateRawLineEquiv sequence hkernel).symm
        (equation588PushoutLineEquivIdentity sequence line) =
      equation588PushoutLineEquivIdentity (equation588FreshSequence sequence hkernel)
        ((equation588FreshPushoutLineEquiv sequence hkernel).symm line) := by
  apply (equation588FreshCandidateRawLineEquiv sequence hkernel).injective
  rw [Equiv.apply_symm_apply,
    equation588FreshCandidateRawLineEquiv_identity, Equiv.apply_symm_apply]

/-- Every literal piece-line projection commutes with the implemented
fresh-to-original raw-line equivalence, with its piece index retained. -/
@[simp] theorem equation588FreshCandidateRawLineEquiv_pieceLine
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : ((equation588FreshSequence sequence hkernel).pieces piece).1.data.incidence.Line) :
    equation588FreshCandidateRawLineEquiv sequence hkernel
        (equation588PieceLineToCandidateRaw
          (equation588FreshSequence sequence hkernel) piece line) =
      equation588PieceLineToCandidateRaw sequence piece line := by
  rw [equation588PieceLineToCandidateRaw,
    equation588FreshCandidateRawLineEquiv_identity,
    equation588FreshPushoutLineEquiv_mk]
  rfl

@[simp] theorem equation588FreshCandidateRawLineEquiv_symm_pieceLine
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588FreshCandidateRawLineEquiv sequence hkernel).symm
        (equation588PieceLineToCandidateRaw sequence piece line) =
      equation588PieceLineToCandidateRaw
        (equation588FreshSequence sequence hkernel) piece line := by
  apply (equation588FreshCandidateRawLineEquiv sequence hkernel).injective
  rw [Equiv.apply_symm_apply, equation588FreshCandidateRawLineEquiv_pieceLine]

end

end Boltzmann.HardSphere
