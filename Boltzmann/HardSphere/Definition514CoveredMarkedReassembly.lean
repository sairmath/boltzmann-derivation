module

public import Boltzmann.HardSphere.Definition514AssembledInitialLinkCoverage
public import Boltzmann.HardSphere.Definition514LaterLayerOuterClassEquiv
public import Boltzmann.HardSphere.Definition514OuterClassChoiceSection

/-!
# Actual marked reassembly when the original links are covered

The correspondence preceding (5.58), printed p. 52, reconstructs the whole
marked molecule from its actual component classes. The existing section
uses a genuine finite assembly. Every original link of that assembly is
now proved internal to a canonical part, including at physical layer one.

Consequently a marked molecule whose own original links are all internal
to canonical parts is isomorphic to that same constructed reassembly of
its actual forward choice. Only the ORIGINAL molecule supplies a coverage
premise: the reconstructed side is discharged by the actual assembly.
The resulting quotient identity is a genuine left-inverse statement on
these original inputs, not a new image subtype or a class-size identity.

There is no ell != 1 restriction here, but the original coverage premise
must not be dropped at ell = 1. The class-varying weighted equation (5.61)
and physical operator factorization remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- The actual finite reassembly of a covered original marked molecule's
forward class choice is genuinely marked-isomorphic to that original. -/
def definition514ActualReassembledMarkedIsoOfInternalLinkCoverage
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (linksInternal : ∀ link : marked.molecule.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot marked.molecule marked.previousLabels),
        marked.molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet marked.molecule marked.previousLabels part) link) :
    Definition514MarkedExactFAtRootIso
      (definition514Equation561ActualPermutationRobustReconstruction
        (definition514Equation561IndependentRHSRealizationOf
          (definition514Equation561IndependentRHSOfClassChoice
            (definition514Equation561ForwardClassChoice marked)))).ambient
      marked := by
  let choice := definition514Equation561ForwardClassChoice marked
  let realization := definition514Equation561IndependentRHSRealizationOf
    (definition514Equation561IndependentRHSOfClassChoice choice)
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  have forward : definition514Equation561ForwardClassChoice reconstructed.ambient = choice := by
    have rightInverse := definition514Equation561MarkedClassChoiceSection_rightInverse choice
    change definition514Equation561ForwardClassChoice reconstructed.ambient = choice
      at rightInverse
    exact rightInverse
  exact definition514MarkedIsoOfEqualClassChoiceOfInternalLinkCoverage
    reconstructed.ambient marked forward
    (definition514Equation561Assembled_links_internal_canonicalParts realization)
    linksInternal

/-- The existing actual section is a left inverse of the original decoder
on every representative with canonical-part coverage of its original links,
including layer-one inputs satisfying that explicit condition. -/
theorem definition514Equation561MarkedClassChoiceSection_leftInverse_of_internalLinkCoverage
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (linksInternal : ∀ link : marked.molecule.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot marked.molecule marked.previousLabels),
        marked.molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet marked.molecule marked.previousLabels part) link) :
    definition514Equation561MarkedClassChoiceSection
        (definition514Equation561MarkedClassChoiceDecoder parameters ell Q
          (definition514MarkedExactFAtRootClass parameters ell Q marked)) =
      definition514MarkedExactFAtRootClass parameters ell Q marked := by
  exact Quotient.sound
    ⟨definition514ActualReassembledMarkedIsoOfInternalLinkCoverage marked linksInternal⟩

end

end Boltzmann.HardSphere
