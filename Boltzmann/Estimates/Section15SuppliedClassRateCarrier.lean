module

public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialRootStatement
public import Boltzmann.Molecule.ActualNativeFreeSpine

/-!
# Section 15 supplied class rate: the artificial-root carrier carries the same whole integral

Locked source: arXiv:2408.07818v3, printed page 178 (Case 2 of the proof of Proposition 6.3:
Proposition 9.7 for the regular family on `M` with artificial root lines; the artificial roots
change no physical datum) and Definition 7.3 / (7.6) (printed p. 64).

The artificial-root carrier `M^{+chosen}` (`Section15QuantitativeTreeArtificialRoot.artificialRoot`)
has the incidence, the initial links, the atom and start layers, the labels and the gain ends of
`M`; only the finish values of the chosen lines become the root sentinel. The whole PLUS object
of a regular qualified input reads no finish value. So the same input on the carrier
(`carrierInput`) has the same PLUS magnitude on the same canonical source measure with the same
epsilon prefactor (`carrier_normalized_eq`, by definitional unfolding).

Nonclaims: no Output or rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateCarrier

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
open scoped ENNReal

noncomputable section

variable {source : InitialGainMolecule} (chosen : Finset source.molecule.data.incidence.Line)
  {d : ℕ} {epsilon : ℝ}

/-- The same regular input on the artificial-root carrier. -/
def carrierInput (input : QualifiedSourceInput source .regular d epsilon) :
    QualifiedSourceInput (artificialRoot source chosen) .regular d epsilon where
  dimension := input.dimension
  full := input.full
  lowest := input.lowest
  labels := input.labels
  tau := input.tau
  fA := input.fA
  initialLinks := input.initialLinks
  presentations := input.presentations

/-- The carrier input reads the same PLUS magnitude. -/
theorem carrierInput_originalPlusQ (input : QualifiedSourceInput source .regular d epsilon)
    (state : Definition73RealAssociatedVariables d source.molecule.data.incidence) :
    (carrierInput chosen input).originalPlusQ state = input.originalPlusQ state :=
  rfl

/-- **The carrier carries the same normalized whole integral** on its canonical source
measure. -/
theorem carrier_normalized_eq (input : QualifiedSourceInput source .regular d epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (artificialRoot source chosen).molecule.data.incidence epsilon) *
      ∫⁻ raw, ENNReal.ofReal ((carrierInput chosen input).originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          (carrierInput chosen input).full).symm raw))
        ∂ActualNativeFreeSpine.actualSource (artificialRoot source chosen).molecule.data
          (artificialRoot source chosen).molecule.wellFormed d epsilon =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        epsilon) *
      ∫⁻ raw, ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
        ∂ActualNativeFreeSpine.actualSource source.molecule.data source.molecule.wellFormed d
          epsilon :=
  rfl

/-- The carrier's canonical presentations are those of the source. -/
theorem carrier_canonicalFamily :
    (artificialRoot source chosen).molecule.wellFormed.definition73AtomBranchPresentationFamily =
      source.molecule.wellFormed.definition73AtomBranchPresentationFamily :=
  rfl

/-- The carrier's canonical schedule is that of the source. -/
theorem carrier_canonicalSchedule :
    (artificialRoot source chosen).molecule.wellFormed.parentAcyclic.definition73AtomLinearization =
      source.molecule.wellFormed.parentAcyclic.definition73AtomLinearization :=
  rfl

end

end Boltzmann.Estimates.Section15SuppliedClassRateCarrier
