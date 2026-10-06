module

public import Boltzmann.HardSphere.Definition514EqualClassChoiceComponents
public import Boltzmann.HardSphere.Definition514ComponentFamilyMarkedIsoGluing
public import Boltzmann.HardSphere.Definition514LaterLayerMarkedGluing
public import Boltzmann.HardSphere.Definition514OuterClassChoiceSection

/-!
# Exact outer class correspondence away from the initial-link layer

The component correspondence preceding (5.58), printed p. 52, is used
inside the weighted equation (5.61). Here equality of the original forward
class choices yields an actual marked isomorphism when every original
initial link is internal to some canonical part on both sides.

For ell different from 1, the source well-formedness and exact single-layer
bounds prove these coverage laws without additional hypotheses. Therefore
the EXISTING outer marked quotient decoder is injective on these layers.
Together with its previously constructed section and surjectivity this
gives an equivalence with the EXISTING independent class-choice carrier;
the inverse is exactly the existing actual finite-assembly section.

Layer 1 remains excluded from the unconditional statements, not repaired
by deleting links or changing the marked carrier. The conditional theorem
continues to expose both original-link coverage laws. The equivalence is
unweighted: the paper's Fun can vary within classes, so neither (5.61) nor
physical Penrose factorization or Proposition 5.16 follows from this alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- Equal actual component class choices reconstruct a genuine marked
isomorphism, provided BOTH complete original link carriers are covered. -/
def definition514MarkedIsoOfEqualClassChoiceOfInternalLinkCoverage
    (source target : Definition514MarkedExactFAtRoot parameters ell Q)
    (equal : definition514Equation561ForwardClassChoice source =
      definition514Equation561ForwardClassChoice target)
    (sourceLinksInternal : ∀ link : source.molecule.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot source.molecule source.previousLabels),
        source.molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet source.molecule source.previousLabels part) link)
    (targetLinksInternal : ∀ link : target.molecule.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot target.molecule target.previousLabels),
        target.molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet target.molecule target.previousLabels part) link) :
    Definition514MarkedExactFAtRootIso source target :=
  definition514ComponentFamilyMarkedIsoOfInternalLinkCoverage source target
    (definition514EqualForwardClassChoiceComponentEquiv source target equal)
    (definition514EqualForwardClassChoiceComponentIso source target equal)
    (definition514EqualForwardClassChoiceComponentIso_previous_mem source target equal)
    sourceLinksInternal targetLinksInternal

/-- Away from layer 1, equal actual class choices give a marked isomorphism
without any extra link-coverage or local-isomorphism hypothesis. -/
def definition514MarkedIsoOfEqualClassChoiceOfLayerNeOne
    (source target : Definition514MarkedExactFAtRoot parameters ell Q)
    (hell : ell ≠ 1)
    (equal : definition514Equation561ForwardClassChoice source =
      definition514Equation561ForwardClassChoice target) :
    Definition514MarkedExactFAtRootIso source target :=
  definition514ComponentFamilyMarkedIsoOfLayerNeOne source target hell
    (definition514EqualForwardClassChoiceComponentEquiv source target equal)
    (definition514EqualForwardClassChoiceComponentIso source target equal)
    (definition514EqualForwardClassChoiceComponentIso_previous_mem source target equal)

/-- The existing original marked quotient decoder is injective for ell ≠ 1.
The proof descends actual reconstructed marked isomorphisms, not counts. -/
theorem definition514Equation561MarkedClassChoiceDecoder_injective_of_layer_ne_one
    (hell : ell ≠ 1) :
    Function.Injective
      (definition514Equation561MarkedClassChoiceDecoder parameters ell Q) := by
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro source target equal
  change definition514Equation561ForwardClassChoice source =
    definition514Equation561ForwardClassChoice target at equal
  exact Quotient.sound
    ⟨definition514MarkedIsoOfEqualClassChoiceOfLayerNeOne source target hell equal⟩

/-- Exact unweighted outer correspondence on the original carriers at
ell ≠ 1. No normalized image subtype replaces either side. -/
def definition514Equation561MarkedClassChoiceEquivOfLayerNeOne
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ)
    (hell : ell ≠ 1) :
    Definition514MarkedExactFAtRootClass parameters ell Q ≃
      Definition514Equation561IndependentClassChoice parameters ell Q :=
  Equiv.ofBijective (definition514Equation561MarkedClassChoiceDecoder parameters ell Q)
    ⟨definition514Equation561MarkedClassChoiceDecoder_injective_of_layer_ne_one hell,
      definition514Equation561MarkedClassChoiceDecoder_surjective⟩

/-- The forward equivalence is literally the existing quotient decoder. -/
theorem definition514Equation561MarkedClassChoiceEquivOfLayerNeOne_apply
    (hell : ell ≠ 1)
    (markedClass : Definition514MarkedExactFAtRootClass parameters ell Q) :
    definition514Equation561MarkedClassChoiceEquivOfLayerNeOne parameters ell Q hell
        markedClass =
      definition514Equation561MarkedClassChoiceDecoder parameters ell Q markedClass :=
  rfl

/-- The inverse is exactly the existing section built from the actual finite
assembly, not an unrelated representative choice. -/
theorem definition514Equation561MarkedClassChoiceEquivOfLayerNeOne_symm_apply
    (hell : ell ≠ 1)
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    (definition514Equation561MarkedClassChoiceEquivOfLayerNeOne parameters ell Q hell).symm
        choice = definition514Equation561MarkedClassChoiceSection choice := by
  apply (definition514Equation561MarkedClassChoiceEquivOfLayerNeOne
    parameters ell Q hell).injective
  exact (Equiv.apply_symm_apply
      (definition514Equation561MarkedClassChoiceEquivOfLayerNeOne parameters ell Q hell)
      choice).trans
    (definition514Equation561MarkedClassChoiceSection_rightInverse choice).symm

end

end Boltzmann.HardSphere
