module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Carrier
public import Boltzmann.HardSphere.Definition514CoveredMarkedReassembly

/-!
# Actual physical-source reassembly for the (5.61) component decomposition

Locked source: arXiv:2408.07818v3, Proposition 5.10, equations (5.25)--(5.26),
and Proposition 5.16, printed p. 52, the correspondence preceding (5.58).

The existing physical Penrose source consists of a no-initial-link base and
an actual finite O-creation trace. Link preservation proves that its created
target has no links; a genuine complete-component restriction also has no
links. Thus the initial-link coverage needed by the already constructed
marked reassembly is DERIVED for those actual physical targets, including
physical layer one. No additional link-coverage or no-link premise is added.

These results reuse the finite assembly and its genuine marked isomorphism.
They do not assert reassembly for the unrestricted first-layer marked
carrier, whose decoder has a recorded counterexample, or identify that
carrier with the physical source. They do not prove a weighted sum formula.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private theorem coveredOfNoLinks
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (noLinks : marked.molecule.1.data.incidence.linkCount = 0) :
    ∀ link : marked.molecule.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot marked.molecule marked.previousLabels),
        marked.molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet marked.molecule marked.previousLabels part) link := by
  intro link
  have impossible : (Identity.equivFin link).val < 0 :=
    noLinks ▸ (Identity.equivFin link).isLt
  omega

/-- Link coverage of an actual physical Penrose-created exact-F target,
derived from its source trace rather than supplied as a target premise. -/
theorem section5Equation561PhysicalCreated_linksCovered
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    {N s : ℕ} {s_le_N : s ≤ N}
    (created : Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N marked.molecule.1) :
    ∀ link : marked.molecule.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot marked.molecule marked.previousLabels),
        marked.molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet marked.molecule marked.previousLabels part) link :=
  coveredOfNoLinks marked
    (definition510Equation525PhysicalCreatedPredicate_linkCount_eq_zero created)

/-- The existing actual finite assembly of the forward classes is genuinely
marked-isomorphic to a physical created input, even in the initial layer. -/
def section5Equation561PhysicalCreated_reassembledMarkedIso
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    {N s : ℕ} {s_le_N : s ≤ N}
    (created : Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N marked.molecule.1) :
    Definition514MarkedExactFAtRootIso
      (definition514Equation561ActualPermutationRobustReconstruction
        (definition514Equation561IndependentRHSRealizationOf
          (definition514Equation561IndependentRHSOfClassChoice
            (definition514Equation561ForwardClassChoice marked)))).ambient
      marked :=
  definition514ActualReassembledMarkedIsoOfInternalLinkCoverage marked
    (section5Equation561PhysicalCreated_linksCovered marked created)

/-- The original decoder/section composite fixes the actual physical
created class. It is the old section and quotient, with no image-carrier
replacement and no choice of a new reconstruction. -/
theorem section5Equation561PhysicalCreated_class_reassembly
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    {N s : ℕ} {s_le_N : s ≤ N}
    (created : Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N marked.molecule.1) :
    definition514Equation561MarkedClassChoiceSection
        (definition514Equation561MarkedClassChoiceDecoder parameters ell Q
          (definition514MarkedExactFAtRootClass parameters ell Q marked)) =
      definition514MarkedExactFAtRootClass parameters ell Q marked :=
  Quotient.sound ⟨section5Equation561PhysicalCreated_reassembledMarkedIso marked created⟩

/-- A genuine complete-component restriction of the physical created
target inherits coverage; this applies to retained physical summands. -/
theorem section5Equation561PhysicalRestriction_linksCovered
    {source : LabeledMolecule}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    {N s : ℕ} {s_le_N : s ≤ N}
    (created : Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N source)
    {components : Finset source.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization
      source.data marked.molecule.1.data components) :
    ∀ link : marked.molecule.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot marked.molecule marked.previousLabels),
        marked.molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet marked.molecule marked.previousLabels part) link :=
  coveredOfNoLinks marked
    (restriction.target_linkCount_eq_zero_of_source
      (definition510Equation525PhysicalCreatedPredicate_linkCount_eq_zero created))

/-- Actual reassembly for a genuine physical component restriction, with
the complete original initial-link carrier discharged by source preservation. -/
def section5Equation561PhysicalRestriction_reassembledMarkedIso
    {source : LabeledMolecule}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    {N s : ℕ} {s_le_N : s ≤ N}
    (created : Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N source)
    {components : Finset source.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization
      source.data marked.molecule.1.data components) :
    Definition514MarkedExactFAtRootIso
      (definition514Equation561ActualPermutationRobustReconstruction
        (definition514Equation561IndependentRHSRealizationOf
          (definition514Equation561IndependentRHSOfClassChoice
            (definition514Equation561ForwardClassChoice marked)))).ambient
      marked :=
  definition514ActualReassembledMarkedIsoOfInternalLinkCoverage marked
    (section5Equation561PhysicalRestriction_linksCovered marked created restriction)

/-- The same original quotient left-inverse law for the actual physical
restriction, including a retained summand at physical layer one. -/
theorem section5Equation561PhysicalRestriction_class_reassembly
    {source : LabeledMolecule}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    {N s : ℕ} {s_le_N : s ≤ N}
    (created : Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N source)
    {components : Finset source.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization
      source.data marked.molecule.1.data components) :
    definition514Equation561MarkedClassChoiceSection
        (definition514Equation561MarkedClassChoiceDecoder parameters ell Q
          (definition514MarkedExactFAtRootClass parameters ell Q marked)) =
      definition514MarkedExactFAtRootClass parameters ell Q marked :=
  Quotient.sound
    ⟨section5Equation561PhysicalRestriction_reassembledMarkedIso marked created restriction⟩

end

end Boltzmann.HardSphere
