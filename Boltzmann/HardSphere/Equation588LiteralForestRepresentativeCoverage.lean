module

public import Boltzmann.HardSphere.LayerCutLiteralForestSourceInput

/-!
# Representative-input coverage of every corrected fixed-root class

The domain below is the literal dependent Sigma of an actual exact regular
representative sequence and a literal initial-forest summand, restricted by
the existing constructor's full inherited-label kernel, terminal root cap,
and complete first-piece realization. It is not an identification with the
printed product of coarse piece classes or the entire summation domain.
Neither the kernel nor the cap is asserted for arbitrary source sequences.

Every supplied corrected fixed-root class has an admissible representative
input: choose a genuine original representative, take its actual cuts and
canonical original forest, then use the proved full reassembly isomorphism.
The literal root finset is retained, including the empty finset. No choice
of representatives is asserted independent of the coarse original class.

Source: Definition 3.3, pages 26--27; Definition 3.20, pages 31--32;
the full-support forest following (5.71), page 54; and (5.87)--(5.88),
pages 57--58. Surjectivity here concerns only this displayed representative
input map, not coarse source-quotient descent, injectivity, a bijection,
finite enumeration, a weight identity, or the full equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The EXACT dependent Sigma of admissible representative-level inputs to
the existing literal-forest constructor. All domain constraints are explicit. -/
abbrev Equation588LiteralForestRepresentativeInput
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  Σ sequence : Equation587ExactRegularRepresentativeSequence parameters ell H,
    {forest : Equation571InitialForestSummand
        (sequence.roots (equation588ZeroRootIndex ell)) //
      Equation588InheritedLabelKernelExact sequence ∧
        H.card ≤ parameters.A ell.1 ∧
          forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1}

/-- Apply the EXISTING constructor to precisely the displayed input fields. -/
def equation588LiteralForestRepresentativeInput_toRootFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    Proposition325SourceExactFRootFiber parameters ell H :=
  equation588CandidateSourceExactFRootFiberOfLiteralInitialForest
    input.1 input.2.2.1 input.2.2.2.1 input.2.1 input.2.2.2.2

/-- Every SUPPLIED corrected representative gives a genuine admissible
input, deriving the forest, full realization, kernel and cap from it. -/
def layerCutLiteralForestRepresentativeInput
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    Equation588LiteralForestRepresentativeInput parameters ell
      (M.labels.rootLabelSet M.data.layers) :=
  ⟨layerCutExactRegularSequence parameters ell M representative,
    (layerCutCanonicalInitialForestRealization parameters ell M representative).1,
    layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative,
    layerCutSource_terminalRootCap parameters ell M representative,
    (layerCutCanonicalInitialForestRealization parameters ell M representative).2⟩

/-- Every class in the literal corrected root fiber is reached by admissible
REPRESENTATIVE inputs, using the actual cut-and-reassemble isomorphism. This
does not descend cutting to a product of coarse piece quotients. -/
theorem equation588LiteralForestRepresentativeInput_toRootFiber_surjective
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :
    Function.Surjective
      (equation588LiteralForestRepresentativeInput_toRootFiber
        (parameters := parameters) (ell := ell) (H := H)) := by
  intro fiber
  rcases fiber with ⟨moleculeClass, rootLabels⟩
  induction moleculeClass using Quotient.inductionOn with
  | h representative =>
      rcases representative with ⟨M, qualifying⟩
      change M.labels.rootLabelSet M.data.layers = H at rootLabels
      subst H
      refine ⟨layerCutLiteralForestRepresentativeInput parameters ell M qualifying, ?_⟩
      exact layerCutLiteralForestSourceExactFRootFiber_eq_original parameters ell M qualifying

end

end Boltzmann.HardSphere
