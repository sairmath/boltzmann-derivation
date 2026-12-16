module

public import Boltzmann.HardSphere.Equation587OriginalSourceFaithfulness
public import Boltzmann.HardSphere.Section5Equation588LiteralInitialForestIndex
public import Boltzmann.HardSphere.Equation588FullPiecesLayerCutRecovery
public import Boltzmann.HardSphere.Section5TerminalAnchoredCoherentIso

/-!
# Original (5.87) gluing is injective on the actual full-piece source domain

Reuse the native consumed-free cut recovery, the original literal forest,
terminal anchoring and proved original-source faithfulness. Fullness is
the explicit no-fixed-end condition on each selected piece. It is NOT
asserted for the broader legacy SourceChoice carrier, where consumed fixed
ends can destroy information. No source quotient or multiplicity premise
is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation588OriginalFullSourceInjectivity
open Boltzmann.Molecule
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Equation587OriginalSourceFaithfulness Section5Equation588
open Section5TerminalAnchoredRegularSequence
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (selectors : Sections parameters) (terminalCap : H.card ≤ parameters.A ell.1)

/-- The already existing native reversible input, read from a full original
choice. All root caps and the entire original forest are derived; no new
source equivalence or extra root-cap assumption is supplied. -/
def consumedFreeInput (choice : SourceChoice selectors ell.1 H)
    (full : ∀ piece, ((sequence selectors choice).pieces piece).1.data.IsFull) :
    ConsumedFreeIndex parameters ell H :=
  LiteralInitialForestIndex.toConsumedFree
    { toEquation587ExactRegularRepresentativeSequence := sequence selectors choice
      forest := forest selectors choice
      realizes := forest_realizes selectors choice
      consumedFree := fun piece => equation588TaggedEdgeConsumed_free_of_isFull
        (sequence selectors choice) piece (full piece)
      rootCaps := fun piece => equation587Sequence_allRootCaps_of_terminalCap
        (sequence selectors choice) terminalCap (equation587CurrentRootIndex piece) }

/-- The native reversible map has EXACTLY the existing original glued
root-fiber value. The only intervening maps are already proved actual
terminal-anchoring and inherited-label presentation isomorphisms. -/
theorem consumedFreeInput_glued (choice : SourceChoice selectors ell.1 H)
    (full : ∀ piece, ((sequence selectors choice).pieces piece).1.data.IsFull) :
    (consumedFreeInput selectors terminalCap choice full).toRootFiber =
      glued selectors terminalCap choice := by
  apply Subtype.ext
  exact Quotient.sound ⟨(Section5TerminalAnchoredCoherentIso.anchoring
    (sequence selectors choice)).candidateIso.trans
      (candidateIsoOfInheritedKernel (anchoredSequence (sequence selectors choice))
        (anchoredSequence_inheritedLabelKernel (sequence selectors choice)))⟩

/-- Equal original glued outputs determine the ENTIRE original source
choice when its selected pieces have no fixed ends. Native cut recovery
derives the coherent maps; rooted section rigidity recovers literal choices. -/
theorem glued_injective_of_full (first second : SourceChoice selectors ell.1 H)
    (firstFull : ∀ piece, ((sequence selectors first).pieces piece).1.data.IsFull)
    (secondFull : ∀ piece, ((sequence selectors second).pieces piece).1.data.IsFull)
    (equal : glued selectors terminalCap first = glued selectors terminalCap second) :
    first = second := by
  let firstInput := consumedFreeInput selectors terminalCap first firstFull
  let secondInput := consumedFreeInput selectors terminalCap second secondFull
  have outputs : firstInput.toRootFiber = secondInput.toRootFiber :=
    (consumedFreeInput_glued selectors terminalCap first firstFull).trans
      (equal.trans (consumedFreeInput_glued selectors terminalCap second secondFull).symm)
  have equivalent : LabeledMoleculeEquivalent (candidate firstInput.sequence)
      (candidate secondInput.sequence) := Quotient.exact (congrArg Subtype.val outputs)
  obtain ⟨iso⟩ := (coherentIso_nonempty_iff_candidateEquivalent firstInput secondInput).mpr equivalent
  exact sourceChoice_eq_of_coherent selectors first second iso

end
end Boltzmann.HardSphere.Equation588OriginalFullSourceInjectivity
