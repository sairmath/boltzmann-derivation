module

public import Boltzmann.HardSphere.Equation587OriginalRecursiveRealization
public import Boltzmann.HardSphere.Equation587OriginalClassDeletion

/-!
# Canonical-cut comparison for the entire original finite source sum

The original supplied classwise deletion family constructs every required
canonical-cut deletion. Finite original choices permit ONE conull set for
all their weights, and hence equality of the complete finite sums. Every
source choice and its coefficient one remain present, including distinct
choices that have the same glued output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalRecursiveCanonicalWeight
open Classical Boltzmann.Molecule MeasureTheory
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open scoped BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (selectors : Sections parameters) (terminalCap : H.card ≤ parameters.A ell.1)

private def input (choice : SourceChoice selectors ell.1 H) :
    Equation588LiteralForestRepresentativeInput parameters ell H :=
  Equation588TerminalAnchoredCanonicalWeight.anchoredInput
    (sequence selectors choice) (forest selectors choice) terminalCap (forest_realizes selectors choice)

/-- The actual independent cut of the glued candidate of this original
source choice. Its source choice is not replaced or identified with it. -/
def canonicalCut (choice : SourceChoice selectors ell.1 H) :
    Equation588LiteralForestRepresentativeInput parameters ell H :=
  equation588LiteralSourceCanonicalCut (input selectors terminalCap choice)

/-- This independently cut input has exactly the original choice's glued
root-fiber value. This equality does not identify the two source indices. -/
theorem canonicalCut_output (choice : SourceChoice selectors ell.1 H) :
    equation588LiteralForestRepresentativeInput_toRootFiber (canonicalCut selectors terminalCap choice) =
      glued selectors terminalCap choice :=
  equation588LiteralSourceCanonicalCut_output (input selectors terminalCap choice)

variable (deleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
  AllODeletedCMolecule ((selectors layer roots).choose c).1.data)

/-- Actual cut deletions follow from the SAME supplied original class
family. No additional cut-deletion family is an assumption. -/
def canonicalDeletions (choice : SourceChoice selectors ell.1 H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    AllODeletedCMolecule ((canonicalCut selectors terminalCap choice).1.pieces piece).1.data :=
  Equation587OriginalClassDeletion.representativeDeletion
    (selectors piece.1 ((canonicalCut selectors terminalCap choice).1.roots (equation587CurrentRootIndex piece)))
    (deleted piece.1 _) ((canonicalCut selectors terminalCap choice).1.pieces piece)

variable (boundaries : ∀ roots (leaf : Equation571InitialForestSummand roots),
    leaf.Edge → InitialLinkBoundaryConvention)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)

/-- The full nested canonical-cut weight on the original terminal H, with
the actual transported original forest boundary and derived cut deletions. -/
def canonicalWeight (choice : SourceChoice selectors ell.1 H) (phases : LabelConfiguration d H) : ℝ :=
  Section5GeometricMixedSourceWeight.iteratedSourceWeight
    (canonicalCut selectors terminalCap choice).1
    (canonicalDeletions selectors terminalCap deleted choice) hd positive tau fA
    (canonicalCut selectors terminalCap choice).2.1
    (Equation588CanonicalCutNestedWeight.canonicalBoundary (input selectors terminalCap choice)
      (Section5TerminalAnchoredNestedWeight.initialBoundary (sequence selectors choice)
        (forest selectors choice) (boundary selectors boundaries choice))) false ell.1 le_rfl
    (Equation588TerminalAnchoredCanonicalWeight.canonicalTerminalConfiguration
      (sequence selectors choice) (forest selectors choice) terminalCap (forest_realizes selectors choice) phases)

/-- One common conull set covers EVERY original finite source choice for
the supplied complete inputs. No source or target weight equality is a
premise, and no choice is dropped from a glued fiber. -/
theorem ae_all_weights_canonical :
    ∀ᵐ phases : LabelConfiguration d H ∂volume, ∀ choice : SourceChoice selectors ell.1 H,
      weight selectors deleted hd positive tau fA boundaries ell.1 H choice.1 phases =
        canonicalWeight selectors terminalCap deleted boundaries hd positive tau fA choice phases := by
  letI : Finite (SourceChoice selectors ell.1 H) := sourceChoice_finite selectors ell.1 H
  apply ae_all_iff.mpr
  intro choice
  have comparison := Equation588TerminalAnchoredCanonicalWeight.ae_terminalSourceWeight_canonicalCut
    (sequence selectors choice) (forest selectors choice) terminalCap (forest_realizes selectors choice)
    (deletions selectors deleted choice) (canonicalDeletions selectors terminalCap deleted choice)
    hd positive tau fA (boundary selectors boundaries choice)
  filter_upwards [comparison] with phases same
  exact (weight_readback selectors deleted boundaries choice hd positive tau fA phases).trans same.symm

/-- The canonical weights are still summed over ALL original source
choices, with their original coefficient one. -/
def canonicalSum (phases : LabelConfiguration d H) : ℝ :=
  letI : Finite (SourceChoice selectors ell.1 H) := sourceChoice_finite selectors ell.1 H
  letI := Fintype.ofFinite (SourceChoice selectors ell.1 H)
  ∑ choice : SourceChoice selectors ell.1 H,
    canonicalWeight selectors terminalCap deleted boundaries hd positive tau fA choice phases

/-- Complete original finite-sum transport on H volume. It retains every
source-fiber multiplicity and does not assert the unit-coefficient target
sum printed in (5.88). -/
theorem ae_sourceSum_canonicalSum :
    sourceSum selectors deleted hd positive tau fA boundaries ell.1 H =ᵐ[volume]
      canonicalSum selectors terminalCap deleted boundaries hd positive tau fA := by
  letI : Finite (SourceChoice selectors ell.1 H) := sourceChoice_finite selectors ell.1 H
  letI := Fintype.ofFinite (SourceChoice selectors ell.1 H)
  filter_upwards [ae_all_weights_canonical selectors terminalCap deleted boundaries hd positive tau fA]
    with phases same
  exact Finset.sum_congr rfl (fun choice _ => same choice)

end
end Boltzmann.HardSphere.Equation587OriginalRecursiveCanonicalWeight
