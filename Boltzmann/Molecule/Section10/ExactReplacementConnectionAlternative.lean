module

public import Boltzmann.Molecule.Section10.ExactConnectionAlternative
public import Boltzmann.Molecule.Section10.InitialLinkBottomReaders

/-!
# Proposition 10.4(9) after replacing the initial links

Locked source: arXiv:2408.07818v3, Remark 10.2 and Proposition 10.4(8)--(9),
printed pages 96--98. The old and new links have the same bottom-end support,
so the proved closed-prefix alternative transports to literal NEW pairs.
The replacement candidate is arbitrary within the position-independent
degree-one-or-two family. Selecting the product-majorizing path forest is
the separate Proposition 10.1 construction, not an assumption hidden here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Boltzmann.HardSphere Section10

variable (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}

/-- The regular closed-prefix alternative with the initial-link branch
stated on actual NEW bottom-end pairs, including the top layer. -/
theorem exactF_closedPrefix_connection_alternative_replacement
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (upper : AtomLayer M.data.layers.bounds)
    (line : M.data.incidence.Line) (crossing : line ∈ M.data.layers.linesCrossingAt upper) :
    (∃ other ∈ M.data.layers.linesCrossingAt upper, other ≠ line ∧
      M.data.incidence.LinesConnectedVia (M.data.layers.regularClosedPrefixAtoms upper) line other) ∨
    M.data.incidence.LineConnectedToCycleWithin M.wellFormed.bondOrientation
      (M.data.layers.regularClosedPrefixAtoms upper) line ∨
    ∃ linked : M.data.incidence.Line,
      (linked = line ∨ M.data.incidence.LinesConnectedVia
        (M.data.layers.regularClosedPrefixAtoms upper) line linked) ∧
      ∃ pair ∈ initialLinkReplacementBottomPairs M hF.1 candidate,
        M.wellFormed.lineEndWellFormed.bottomEndOf linked ∈ pair := by
  rcases M.exactF_closedPrefix_connection_alternative hF upper line crossing with
    connected | cyclic | linked
  · exact Or.inl connected
  · exact Or.inr (Or.inl cyclic)
  · exact Or.inr (Or.inr
      ((formsInitialLinkWithin_iff_replacement_bottom_pairs M hF.1 candidate _ line).mp linked))

/-- The corresponding error-class theorem keeps the exact below-top
restriction while using the same literal replacement bottom pairs. -/
theorem exactFError_closedPrefix_connection_alternative_replacement
    (hF : MoleculeData.ExactIsFErrorRepresentative parameters M)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (upper : AtomLayer M.data.layers.bounds) (below : upper.1 < parameters.ell)
    (line : M.data.incidence.Line) (crossing : line ∈ M.data.layers.linesCrossingAt upper) :
    (∃ other ∈ M.data.layers.linesCrossingAt upper, other ≠ line ∧
      M.data.incidence.LinesConnectedVia (M.data.layers.regularClosedPrefixAtoms upper) line other) ∨
    M.data.incidence.LineConnectedToCycleWithin M.wellFormed.bondOrientation
      (M.data.layers.regularClosedPrefixAtoms upper) line ∨
    ∃ linked : M.data.incidence.Line,
      (linked = line ∨ M.data.incidence.LinesConnectedVia
        (M.data.layers.regularClosedPrefixAtoms upper) line linked) ∧
      ∃ pair ∈ initialLinkReplacementBottomPairs M hF.1 candidate,
        M.wellFormed.lineEndWellFormed.bottomEndOf linked ∈ pair := by
  rcases M.exactFError_closedPrefix_connection_alternative hF upper below line crossing with
    connected | cyclic | linked
  · exact Or.inl connected
  · exact Or.inr (Or.inl cyclic)
  · exact Or.inr (Or.inr
      ((formsInitialLinkWithin_iff_replacement_bottom_pairs M hF.1 candidate _ line).mp linked))

end Boltzmann.Molecule.LabeledMolecule
