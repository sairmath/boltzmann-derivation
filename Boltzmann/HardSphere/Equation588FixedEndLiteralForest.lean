module

public import Boltzmann.HardSphere.Equation588FixedEndExactSequence
public import Boltzmann.HardSphere.Equation588InitialForestSummandBridge

/-!
# The genuine empty initial-forest factor for the fixed-end sequence

The zero root set is literally empty and the first actual source piece has
no initial links. The empty unordered-pair graph is a forest with full
support on that empty vertex carrier. Its complete pair set realizes the
first source piece, thereby constructing actual exact pregluing data.

Source: the literal forest summation after (5.71), page 54, and the
unchanged forest factor in (5.87)--(5.88), pages 57--58. No forest,
realization, support, or label-kernel premise is introduced. No full sum
identity or arbitrary source-class descent follows from this source input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics SingleCollisionFixedEnd

noncomputable section

private theorem emptyPairGraph_isForest (H0 : Finset ℕ) :
    (equation571InitialPairGraph (∅ : Finset (Sym2 (Equation571InitialVertex H0)))).IsForest := by
  let graph := equation571InitialPairGraph (∅ : Finset (Sym2 (Equation571InitialVertex H0)))
  apply graph.isForest_of_accountingCertificate
  exact
    { edgeVertex := fun edge => False.elim (Finset.notMem_empty _ edge.2)
      componentRoot := graph.componentRepresentative
      edgeVertex_injective := fun edge => False.elim (Finset.notMem_empty _ edge.2)
      componentRoot_component := by
        intro component
        change Quotient.mk graph.componentSetoid (Quotient.out component) = component
        exact Quotient.out_eq component
      edgeVertex_ne_componentRoot := fun edge => False.elim (Finset.notMem_empty _ edge.2) }

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (hLambda : ∀ piece : PositiveCumulantLayerIndex ell.1,
  1 < parameters.Lambda piece.1)

/-- The actual literal initial forest, on exactly the sequence's H0. -/
def fixedEndExactSequence_initialForest :
    Equation571InitialForestSummand
      ((fixedEndExactSequence parameters ell hLambda).roots
        (equation588ZeroRootIndex ell)) where
  pairs := ∅
  forest := emptyPairGraph_isForest _
  fullSupport vertex := by
    have subset : (fixedEndExactSequence parameters ell hLambda).roots
        (equation588ZeroRootIndex ell) ⊆ (∅ : Finset ℕ) := by
      rw [fixedEndExactSequence_zeroRoot]
    exact False.elim (Finset.notMem_empty _ (subset vertex.2))

/-- Complete unordered-pair realization follows from the genuine empty
first-piece link carrier, not merely from an equality of label supports. -/
theorem fixedEndExactSequence_initialForest_realizes :
    (fixedEndExactSequence_initialForest parameters ell hLambda).Realizes
      ((fixedEndExactSequence parameters ell hLambda).pieces
        (equation588FirstPositiveLayer ell)).1 := by
  change Finset.image _
      (singleCollisionFixedBottomMolecule 1).data.incidence.linkFinset =
    Finset.image _ ∅
  rw [Finset.image_empty]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro pair member
  obtain ⟨link, _, _⟩ := Finset.mem_image.mp member
  exact Fin.elim0 link.val

/-- The complete displayed sequence and literal forest give actual exact
pregluing data with no extra support assumption. -/
def fixedEndExactPregluingData :
    Equation588ExactRegularPregluingData parameters ell (Finset.Icc 1 2) :=
  equation588PregluingDataOfLiteralInitialForest
    (fixedEndExactSequence parameters ell hLambda)
    (fixedEndExactSequence_initialForest parameters ell hLambda)
    (fixedEndExactSequence_initialForest_realizes parameters ell hLambda)

/-- This pregluing constructor retains the very same representative sequence. -/
@[simp] theorem fixedEndExactPregluingData_toSequence :
    (fixedEndExactPregluingData parameters ell hLambda).toEquation587ExactRegularRepresentativeSequence =
      fixedEndExactSequence parameters ell hLambda := rfl

end

end Boltzmann.HardSphere
