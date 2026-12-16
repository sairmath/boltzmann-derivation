module

public import Boltzmann.Molecule.Definition73ODeletionAssembledTrajectory
public import Boltzmann.Molecule.Definition73ODeletionRetainedRegularity
public import Boltzmann.Molecule.Governing

/-!
# Actual regular states along an entire certified all-O deletion

Locked source: arXiv:2408.07818v3, Definitions 3.1(2),(5a),
3.10--3.11 and 3.17, equations (7.3)--(7.4), and Remark 7.4,
printed pages 26--31 and 64--65. Every well-formed molecule already
has actual two-branch coordinates: its literal bottom-port pair and
the unique serial top partners construct the complete presentation.
The family below uses that existing construction, not an additional
existence, target alignment or arbitrary four-port selection premise.

The state transport independently follows the actual AllODeletion
constructors. Each step applies the existing upper-representative phase
map and literal inverse retained-atom clock; the done case is identity.
Original strict parent order propagates along the actual reflected
parent paths. Complete regularity propagates through a genuinely
constructed intermediate presentation family at every step. The final
regularity conclusion holds for ANY genuine target family; even the
done case changes presentations using the proved intrinsic invariance.

All real diameters, natural dimensions and real atom clocks remain.
Empty lines and the zero-step C-molecule case are retained. No target
regularity, target family existence, time injectivity, nonnegative atom
times, positive diameter, layer-domain membership or fullness is supplied.
This constructs state transport and its regularity/order invariants,
not an iterated trajectory equality, physical grazing removal, singular
measure identity, shortened Footnote 6 oracle or prescribed dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace MoleculeData.WellFormed

/-- Actual bottom valence and the unique literal serial top partners
construct a genuine presentation at every atom of a well-formed molecule. -/
def definition73AtomBranchPresentationFamily {data : MoleculeData}
    (hWF : data.WellFormed) :
    data.incidence.Definition73AtomBranchPresentationFamily :=
  fun atom ↦ RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair
    hWF.linePathWellFormed
    (data.incidence.bottomPortPair hWF.atomsHaveTwoBottomPorts atom)

end MoleculeData.WellFormed

namespace AllODeletion

variable {source target : MoleculeData} {d : ℕ}

/-- Recursively apply the actual one-step phase and retained-time maps;
the zero-step deletion keeps the entire original state literally. -/
def definition73RealAssociatedStateTransport :
    {source target : MoleculeData} → AllODeletion source target →
      Definition73AllEdgeRealAssociatedVariables d source.incidence →
        Definition73AllEdgeRealAssociatedVariables d target.incidence
  | _, _, .done _ _ _, state => state
  | _, _, .step first rest, state =>
      definition73RealAssociatedStateTransport rest
        (first.definition73RealAssociatedStateTransport state)

/-- Each actual reflected parent path transports the original strict
ordering to the literal final atom clocks, without a target-order premise. -/
theorem strictParentOrder_definition73RealAssociatedStateTransport
    (deletion : AllODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (horder : ∀ parent child, source.incidence.Parent parent child →
      state.2 child < state.2 parent) :
    ∀ parent child, target.incidence.Parent parent child →
      (deletion.definition73RealAssociatedStateTransport state).2 child <
        (deletion.definition73RealAssociatedStateTransport state).2 parent := by
  induction deletion with
  | done _ _ _ => exact horder
  | step first rest ih =>
      exact ih (first.definition73RealAssociatedStateTransport state)
        (first.strictParentOrder_atomEquiv_symm state.2 horder)

/-- Complete regularity survives every actual deletion, for any genuine
final presentation family. Intermediate families are constructed from
the actual well-formed molecules, not assumed to exist or align. -/
theorem all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
    (deletion : AllODeletion source target)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon) :
    ∀ targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ atom, deletion.definition73RealAssociatedStateTransport state ∈
        (targetPresentations atom).definition73RegularContactStateSet epsilon := by
  induction deletion with
  | done _ wellFormed _ =>
      intro targetPresentations atom
      change state ∈ (targetPresentations atom).definition73RegularContactStateSet epsilon
      rw [← RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
        wellFormed.linePathWellFormed (sourcePresentations atom) (targetPresentations atom) epsilon]
      exact hregular atom
  | step first rest ih =>
      let intermediatePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have intermediateRegular : ∀ atom,
          first.definition73RealAssociatedStateTransport state ∈
            (intermediatePresentations atom).definition73RegularContactStateSet epsilon :=
        first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
          sourcePresentations intermediatePresentations epsilon state hregular
      exact ih intermediatePresentations
        (first.definition73RealAssociatedStateTransport state) intermediateRegular

end AllODeletion

end

end Boltzmann.Molecule
