module

public import Boltzmann.HardSphere.Equation571InitialForestUniqueness
public import Boltzmann.HardSphere.Equation571CanonicalInitialForest

/-!
# Exact existence and uniqueness domain of the literal initial forest

Source: Definition 3.1(3), printed page 26; the forest L after (5.71),
printed page 54; and (5.87)--(5.88), printed pages 57--58, of the locked
arXiv:2408.07818v3 paper.

At lowest layer one, a unique literal forest on H0 realizes a molecule
exactly when its actual initial-link support is H0 and its complete bottom
initial-link graph is a forest. The inverse constructs the canonical pair
forest. An explicit equivalence retains the whole realization subtype,
not merely the truth of an existence proposition.

For exact pregluing data with the explicit inherited-label kernel, complete
corrected representative membership is equivalent to the terminal root cap
and unique literal first-piece forest realization. This closes the forest-
realization domain only. It does not remove the label kernel, construct an
arbitrary qualified molecule, descend gluing to source quotient classes,
prove reverse layer coverage, enumerate a root fiber, or prove either full
summation identity (5.71) or (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

def equation571InitialForestRealizationOfSupportAndBottomForest
    (H0 : Finset ℕ) (M : LabeledMolecule)
    (hLo : M.data.layers.bounds.ellLo = 1)
    (hsupport : initialLinkLabelSet M = H0)
    (hforest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) :
    {forest : Equation571InitialForestSummand H0 // forest.Realizes M} := by
  subst H0
  exact ⟨equation571CanonicalInitialForest M hLo hforest,
    equation571CanonicalInitialForest_realizes M hLo hforest⟩

theorem equation571InitialForest_existsUnique_realizes_iff
    (H0 : Finset ℕ) (M : LabeledMolecule)
    (hLo : M.data.layers.bounds.ellLo = 1) :
    (∃! forest : Equation571InitialForestSummand H0, forest.Realizes M) ↔
      initialLinkLabelSet M = H0 ∧
        M.data.BottomInitialLinkGraphIsForest M.wellFormed := by
  constructor
  · rintro ⟨forest, identification, _unique⟩
    exact ⟨forest.initialLinkLabelSet_eq_of_realizes M identification,
      forest.bottomInitialLinkGraphIsForest_of_realizes M identification hLo⟩
  · rintro ⟨hsupport, hforest⟩
    let realization := equation571InitialForestRealizationOfSupportAndBottomForest
      H0 M hLo hsupport hforest
    refine ⟨realization.1, realization.2, ?_⟩
    intro second identification
    exact Equation571InitialForestSummand.eq_of_realizes
      M second realization.1 identification realization.2

def equation571InitialForestRealizationEquivSupportAndBottomForest
    (H0 : Finset ℕ) (M : LabeledMolecule)
    (hLo : M.data.layers.bounds.ellLo = 1) :
    {forest : Equation571InitialForestSummand H0 // forest.Realizes M} ≃
      PLift (initialLinkLabelSet M = H0 ∧
        M.data.BottomInitialLinkGraphIsForest M.wellFormed) where
  toFun realization := ⟨
    realization.1.initialLinkLabelSet_eq_of_realizes M realization.2,
    realization.1.bottomInitialLinkGraphIsForest_of_realizes M realization.2 hLo⟩
  invFun facts := equation571InitialForestRealizationOfSupportAndBottomForest
    H0 M hLo facts.down.1 facts.down.2
  left_inv _ :=
    (Equation571InitialForestSummand.realization_subsingleton H0 M).allEq _ _
  right_inv _ := Subsingleton.elim _ _

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

theorem equation588Sequence_existsUnique_literalInitialForest_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    (∃! forest : Equation571InitialForestSummand
        (sequence.roots (equation588ZeroRootIndex ell)),
      forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1) ↔
      initialLinkLabelSet (sequence.pieces (equation588FirstPositiveLayer ell)).1 =
          sequence.roots (equation588ZeroRootIndex ell) ∧
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
          (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed :=
  equation571InitialForest_existsUnique_realizes_iff _ _
    (equation588Piece_singleLayerAt sequence (equation588FirstPositiveLayer ell)).1

theorem equation588Pregluing_existsUnique_literalInitialForest_iff
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    (∃! forest : Equation571InitialForestSummand
        (data.roots (equation588ZeroRootIndex ell)), forest.Realizes data.firstPiece) ↔
      data.firstPiece.data.BottomInitialLinkGraphIsForest data.firstPiece.wellFormed := by
  simpa only [Equation588ExactRegularPregluingData.firstPiece] using
    (equation588Sequence_existsUnique_literalInitialForest_iff
      data.toEquation587ExactRegularRepresentativeSequence).trans
        (and_iff_right data.firstInitialLinkLabelSet_eq)

theorem equation588Candidate_exactIsFRepresentative_iff_terminalCap_and_uniqueLiteralForest
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence) :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
        (equation588CandidateLabeledMolecule
          data.toEquation587ExactRegularRepresentativeSequence hkernel) ↔
      H.card ≤ parameters.A ell.1 ∧
        ∃! forest : Equation571InitialForestSummand
          (data.roots (equation588ZeroRootIndex ell)), forest.Realizes data.firstPiece := by
  rw [equation588Candidate_exactIsFRepresentative_iff_terminalCap_and_firstForest,
    equation588Pregluing_existsUnique_literalInitialForest_iff]
  rfl

end

end Boltzmann.HardSphere
