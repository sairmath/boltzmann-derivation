module

public import Boltzmann.HardSphere.Section5InitialGainRecursiveSource
public import Boltzmann.HardSphere.Section5InitialGainForestRealization
public import Boltzmann.HardSphere.Section5InitialGainNativeGluing
public import Boltzmann.HardSphere.Definition514LiteralOverlapOrderSplit
public import Boltzmann.HardSphere.Section5Equation588TerminalAnchoring

/-!
# The actual initial gain decoration of every corrected source

Read the selected first representative and the same zero-layer forest from
the finite recursive source. The previous-label inclusion and ordinary-edge
realization construct its genuine gain ends, with no new support hypothesis.
The existing native gluing then carries that exact decoration to the output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainRecursiveSource
open Classical Boltzmann.Molecule
open Equation587OriginalRecursiveChoices (Sections)
noncomputable section

variable {parameters : Proposition325Parameters} (selectors : Sections parameters)
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (choice : SourceChoice selectors ell.1 H)

private def firstPiece : Definition57OneLayerMolecule 1 :=
  definition514ExactFAtRootOneLayerMolecule
    ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell))

private theorem initialIncluded :
    (sequence selectors choice).roots (equation588ZeroRootIndex ell) ⊆
      (firstPiece selectors choice).molecule.labels.labelSet :=
  (sequence selectors choice).previousRoot_subset_labelSet (equation588FirstPositiveLayer ell)

/-- Every original gain label is retained on its actual selected bottom end. -/
def initialGain : InitialGainSet
    ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1.data :=
  Section5InitialGainForestRealization.gain (firstPiece selectors choice)
    (forest selectors choice) (initialIncluded selectors choice) (forest_realizes selectors choice)

theorem initialGain_labels :
    (initialGain selectors choice).labelSet
        ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1 =
      (forest selectors choice).gainSet :=
  Section5InitialGainForestRealization.gain_labels (firstPiece selectors choice)
    (forest selectors choice) (initialIncluded selectors choice) (forest_realizes selectors choice)

theorem initialGain_card :
    (initialGain selectors choice).ends.card = (forest selectors choice).gainSet.card :=
  Section5InitialGainForestRealization.gain_card (firstPiece selectors choice)
    (forest selectors choice) (initialIncluded selectors choice) (forest_realizes selectors choice)

theorem initialGain_support_labels :
    (initialGain selectors choice).supportLabelSet
        ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1 =
      (sequence selectors choice).roots (equation588ZeroRootIndex ell) :=
  Section5InitialGainForestRealization.gain_support_labels (firstPiece selectors choice)
    (forest selectors choice) (initialIncluded selectors choice) (forest_realizes selectors choice)

/-- The existing terminal-anchored native output carries this source's exact
gain ends. Its original terminal labels are retained without a label-kernel
hypothesis on the incoming representative sequence. -/
def decoratedCandidate : InitialGainMolecule where
  molecule := Section5Equation588.candidate (sequence selectors choice)
  gain := equation588CandidateInitialGainSet (sequence selectors choice) (initialGain selectors choice)

/-- The output spends precisely the isolated-vertex factor of its original leaf. -/
theorem decoratedCandidate_gain_factor
    (d : ℕ) (epsilon : ℝ) :
    (decoratedCandidate selectors choice).gain.factor d epsilon =
      initialLinkFarFactor d epsilon ^ (forest selectors choice).gainSet.card := by
  change (equation588CandidateInitialGainSet (sequence selectors choice)
    (initialGain selectors choice)).factor d epsilon = _
  rw [equation588CandidateInitialGainSet_factor]
  simp only [InitialGainSet.factor, initialGain_card]

end
end Boltzmann.HardSphere.Section5InitialGainRecursiveSource
