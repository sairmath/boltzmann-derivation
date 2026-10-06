module

public import Boltzmann.HardSphere.Equation588CandidateFrontierReduced

/-!
# The equation-(5.87) index set with its Definition-3.20 clauses

Locked source: arXiv:2408.07818v3, Definition 3.20(1a) and (1c), printed
page 31; equations (5.87)-(5.88) and the gluing correspondence, printed pages
57-58.

Equation (5.87) rewrites the sum over `[M] ∈ F_{Λ_ℓ}` with `r(M) = H` as a sum
over the layer decomposition `(M_1, …, M_ℓ)` of `M` together with the root
sets `H_0, …, H_ℓ`.  The index set is therefore the set of tuples that arise
from a molecule of `F_{Λ_ℓ}`, and every clause of Definition 3.20(1) that
constrains `M` constrains the tuple.

Two of those clauses are not properties of a single piece and were left as
the two open conditions of `equation588Candidate_exactIsFRepresentative_iff_rootCaps_and_forest`:

* Definition 3.20(1a): `|r(M_{ℓ'})| ≤ A_{ℓ'}` for each `ℓ' ∈ [1 : ℓ]`, a cap on
  each root set `H_{ℓ'}`;
* Definition 3.20(1c): the initial-link graph on `p(M_1)` is a forest, a
  condition on the layer-one piece.

A third condition, `Equation588InheritedLabelKernelExact`, says that two
piece lines carrying the same label are the same particle line of `M`
continued across adjacent layers.  It expresses that the pieces inherit one
injective labeling from `M`, which is what "the layer decomposition of a
labeled molecule" means.

This file records the three as fields of the index datum.  With them the
equation-(5.88) candidate is a corrected regular representative outright.
Nothing here proves that the candidate map is a bijection onto `F_{Λ_ℓ}` at
root `H`, states equation (5.88) as a summation identity, or removes the
literal fixed-end obstruction recorded for the reverse direction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- An equation-(5.87) index datum: coherent pieces with the zero root set
identified as the initial-link support, together with the Definition-3.20
clauses (1a) and (1c) and the inherited-label kernel. -/
structure Equation588ExactRegularIndexDatum
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (H : Finset ℕ)
    extends Equation588ExactRegularPregluingData parameters ell H where
  /-- Definition 3.20(1a): `|r(M_{ℓ'})| ≤ A_{ℓ'}`. -/
  rootCaps : ∀ piece : PositiveCumulantLayerIndex ell.1,
    (roots (equation587CurrentRootIndex piece)).card ≤ parameters.A piece.1
  /-- Definition 3.20(1c): the initial-link graph of the layer-one piece is a
  forest. -/
  firstInitialLinkForest :
    (pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
      (pieces (equation588FirstPositiveLayer ell)).1.wellFormed
  /-- The pieces inherit one injective labeling from the molecule they
  decompose. -/
  labelKernel : Equation588InheritedLabelKernelExact toEquation587ExactRegularRepresentativeSequence

/-- The underlying coherent sequence of an index datum. -/
abbrev Equation588ExactRegularIndexDatum.sequence
    (datum : Equation588ExactRegularIndexDatum parameters ell H) :
    Equation587ExactRegularRepresentativeSequence parameters ell H :=
  datum.toEquation588ExactRegularPregluingData.toEquation587ExactRegularRepresentativeSequence

/-- The glued equation-(5.88) candidate of an index datum. -/
abbrev Equation588ExactRegularIndexDatum.candidate
    (datum : Equation588ExactRegularIndexDatum parameters ell H) : LabeledMolecule :=
  equation588CandidateLabeledMolecule datum.sequence datum.labelKernel

/-- **The candidate of an index datum is a corrected regular representative.**
Every condition of the reduced frontier is a field of the datum. -/
theorem Equation588ExactRegularIndexDatum.candidate_exactIsFRepresentative
    (datum : Equation588ExactRegularIndexDatum parameters ell H) :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) datum.candidate :=
  equation588Candidate_exactIsFRepresentative_of_rootCaps_and_forest
    datum.toEquation588ExactRegularPregluingData datum.labelKernel datum.rootCaps
    datum.firstInitialLinkForest

end

end Boltzmann.HardSphere
