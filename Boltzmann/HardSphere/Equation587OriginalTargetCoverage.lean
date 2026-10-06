module

public import Boltzmann.HardSphere.Equation587OriginalSequenceEncoding
public import Boltzmann.HardSphere.Equation587OriginalGluedNaturality

/-!
# Faithful target coverage of the full original recursive source carrier

Encode the actual temporal cuts and their complete canonical forest in
the ORIGINAL SourceChoice, then transport to any specified representative
sections. The existing complete cut-reassembly isomorphism proves that
gluing returns the supplied original exact-F representative. Quotient
induction covers the entire original target root fiber. No deletion
family, Full/consumed-free restriction or target-coverage premise occurs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalTargetCoverage
open Classical Boltzmann.Molecule
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Equation587OriginalSequenceSections Equation587OriginalSequenceEncoding
open Equation587OriginalTreeRelabeling Equation587OriginalGluedNaturality
open Section5TerminalAnchoredRegularSequence Section5Equation588
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (selectors : Sections parameters)

/-- Encode an actual admissible representative input in the FULL original
recursive carrier, then use its existing complete section equivalence. -/
def ofInput (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    SourceChoice selectors ell.1 H :=
  sectionSourceChoiceEquiv (sequenceSections input.1) selectors ell.1 H
    (sourceChoice input.1 input.2.1 input.2.2.2.2)

private def anchored_to_original
    (source : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (kernel : Equation588InheritedLabelKernelExact source) :
    LabeledMoleculeIso
      (equation588CandidateLabeledMolecule (anchoredSequence source)
        (anchoredSequence_inheritedLabelKernel source))
      (equation588CandidateLabeledMolecule source kernel) :=
  (candidateIsoOfInheritedKernel (anchoredSequence source)
    (anchoredSequence_inheritedLabelKernel source)).symm.trans
      ((Section5TerminalAnchoredCoherentIso.anchoring source).candidateIso.symm.trans
        (candidateIsoOfInheritedKernel source kernel))

/-- The encoded original choice has the SAME actual representative-level
glued output. Its forest realization and all label kernels were constructed
or supplied as the exact existing representative input fields. -/
theorem glued_ofInput (terminalCap : H.card ≤ parameters.A ell.1)
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    glued selectors terminalCap (ofInput selectors input) =
      equation588LiteralForestRepresentativeInput_toRootFiber input := by
  unfold ofInput
  refine (glued_section (sequenceSections input.1) selectors
    (sourceChoice input.1 input.2.1 input.2.2.2.2) terminalCap).trans ?_
  have coherent : CoherentIso
      (sequence (sequenceSections input.1) (sourceChoice input.1 input.2.1 input.2.2.2.2)) input.1 := by
    rw [sequence_sourceChoice]
    exact CoherentIso.refl input.1
  apply Subtype.ext
  exact Quotient.sound ⟨(Section5TerminalAnchoredCoherentIso.candidateIso coherent).trans
    (anchored_to_original input.1 input.2.2.1)⟩

/-- Use the original target molecule's ACTUAL qualified cuts, literal root
family and full canonical forest. Every source condition is derived by the
existing cut constructions before encoding the original recursive choice. -/
def ofMolecule (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    SourceChoice selectors ell.1 (M.labels.rootLabelSet M.data.layers) :=
  ofInput selectors (layerCutLiteralForestRepresentativeInput parameters ell M representative)

/-- Genuine original-source gluing of those actual cuts returns the
original exact-F target class, including its literal root labels and ends. -/
theorem glued_ofMolecule (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    (terminalCap : (M.labels.rootLabelSet M.data.layers).card ≤ parameters.A ell.1) :
    glued selectors terminalCap (ofMolecule selectors M representative) =
      ExactDefinition320FRootFiber.mk M representative :=
  (glued_ofInput selectors terminalCap
    (layerCutLiteralForestRepresentativeInput parameters ell M representative)).trans
      (layerCutLiteralForestSourceExactFRootFiber_eq_original parameters ell M representative)

/-- Every class of the ENTIRE original fixed-H target is reached by an
actual original SourceChoice, for every representative-section family.
The witnesses above come from real cuts, not an assumed right inverse. -/
theorem glued_surjective (terminalCap : H.card ≤ parameters.A ell.1) :
    Function.Surjective (glued selectors terminalCap) := by
  rintro ⟨moleculeClass, rootLabels⟩
  induction moleculeClass using Quotient.inductionOn with
  | h representative =>
      rcases representative with ⟨M, qualifying⟩
      change M.labels.rootLabelSet M.data.layers = H at rootLabels
      subst H
      exact ⟨ofMolecule selectors M qualifying, glued_ofMolecule selectors M qualifying terminalCap⟩

/-- Choose the cut-derived original source witness for every original
target. This choice is made only after faithful target coverage is proved. -/
def rightInverse (terminalCap : H.card ≤ parameters.A ell.1)
    (target : Proposition325SourceExactFRootFiber parameters ell H) :
    SourceChoice selectors ell.1 H :=
  Classical.choose (glued_surjective selectors terminalCap target)

/-- The constructed map is a right inverse of the original glued map.
No injectivity or unit weighted fiber contribution is inferred. -/
theorem glued_rightInverse (terminalCap : H.card ≤ parameters.A ell.1)
    (target : Proposition325SourceExactFRootFiber parameters ell H) :
    glued selectors terminalCap (rightInverse selectors terminalCap target) = target :=
  Classical.choose_spec (glued_surjective selectors terminalCap target)

end
end Boltzmann.HardSphere.Equation587OriginalTargetCoverage
