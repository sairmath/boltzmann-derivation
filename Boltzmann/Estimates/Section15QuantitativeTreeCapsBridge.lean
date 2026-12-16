module

public import Boltzmann.Estimates.Prop97Section15Caps
public import Boltzmann.Estimates.Section15QuantitativeTreeInterface

/-!
# Section 15 tree: GAIN's frozen caps are the artificial-root caps

GAIN froze the one cap record of the Chapter 15 artificial-root consumer as
`Proposition97Qualified.section15Caps` (top particle cap `3Λℓ + 2`, top cluster
cap `3Λℓ + 1`, recollision cap `2Γ`, all other caps and record fields those of
`fParameters`). The artificial-root files of the tree use
`Section15QuantitativeTreeArtificialRoot.artificialParameters`, written with
the same fields before GAIN's definition existed. The two records are equal
by `rfl`, so every qualification proved for `artificialParameters` is a
qualification for GAIN's `section15Caps`, and a producer stated by GAIN for
`section15Caps` is the tree's `Section15CapsProducer`.

Nonclaims: no Proposition 9.7 producer for these caps is supplied here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot

/-- The artificial-root caps of the tree are GAIN's frozen `section15Caps`. -/
theorem artificialParameters_eq_section15Caps (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    artificialParameters parameters ell = section15Caps parameters ell :=
  rfl

/-- A producer stated by GAIN on its frozen `section15Caps` record is the
tree's `Section15CapsProducer`. -/
theorem section15CapsProducer_of_section15Caps (d Gamma L : ℕ) (constants : Constants)
    (epsilonZero : ℝ)
    (producer : ∀ parameters : Proposition325Parameters,
      parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
      parameters.epsilon < epsilonZero →
      ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ carrier : InitialGainMolecule,
        QualifiedMember (section15Caps parameters ell) .regular carrier →
        ∀ roots : ExplicitRoots carrier,
        ∀ input : QualifiedSourceInput carrier .regular d parameters.epsilon,
          ActualInputAligned parameters input → Nonempty (OutputAtRoots constants roots input)) :
    Section15CapsProducer d Gamma L constants epsilonZero := by
  intro parameters compatible sameL sameGamma small ell carrier member roots input aligned
  rw [artificialParameters_eq_section15Caps] at member
  exact producer parameters compatible sameL sameGamma small ell carrier member roots input aligned

end Boltzmann.Estimates.Section15QuantitativeTree
