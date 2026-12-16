module

public import Boltzmann.Molecule.ActualOperationWholeCuts

/-!
# Current-coordinate transport for whole-molecule cuts

The terminal charts retain every actual complete component, every empty-edge
phase and every signed clock.  Their composite therefore transports arbitrary
current splitting cells between two actual trees on the same source, in both
directions.  No event-descent premise or nonempty-atom premise is used.

The whole-cut specialization reads a cell of `cutAll tree A` on the scheduled
tree `graftAll tree A`.  Each tree has its own existing native ordered
realization; equality of atom blocks is not used to claim equality of complete
terminal orders.  The functional comparison is instead the already-proved
equality of both actual terminal measures with their common source measure.

This module concerns cuts and current splitting cells only.  It does not
identify a restored deletion observable with the paper's unchanged `Q`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalDistributionRealization
open RawIncidence RawIncidence.OperationTree
open scoped ENNReal

noncomputable section

variable (d : ℕ) {data : MoleculeData} {wf : data.WellFormed}

/-- The full terminal-coordinate family, including atom-free components. -/
abbrev WholeCutCoordinates (tree : CutTree data wf) :=
  (terminal : TerminalComponent tree) →
    Definition73RealAssociatedVariables d (terminalData tree terminal).incidence

/-- Reconstruct the complete source state, then read another actual tree's
complete terminal coordinates.  This is a measurable equivalence. -/
def terminalCoordinateTransport (sourceTree targetTree : CutTree data wf) :
    WholeCutCoordinates d sourceTree ≃ᵐ WholeCutCoordinates d targetTree :=
  (terminalMeasurableEquiv sourceTree d).symm.trans
    (terminalMeasurableEquiv targetTree d)

/-- Transport reads the target's actual chart on the same complete state. -/
theorem terminalCoordinateTransport_chart (sourceTree targetTree : CutTree data wf)
    (state : Definition73RealAssociatedVariables d data.incidence) :
    terminalCoordinateTransport d sourceTree targetTree
        (terminalMeasurableEquiv sourceTree d state) =
      terminalMeasurableEquiv targetTree d state := by
  change terminalMeasurableEquiv targetTree d
      ((terminalMeasurableEquiv sourceTree d).symm
        (terminalMeasurableEquiv sourceTree d state)) = _
  rw [MeasurableEquiv.symm_apply_apply]

/-- Transport preserves the complete reconstructed state, not only atom
clocks or nonempty-edge coordinates. -/
theorem terminalCoordinateTransport_readback (sourceTree targetTree : CutTree data wf)
    (input : WholeCutCoordinates d sourceTree) :
    (terminalMeasurableEquiv targetTree d).symm
        (terminalCoordinateTransport d sourceTree targetTree input) =
      (terminalMeasurableEquiv sourceTree d).symm input := by
  change (terminalMeasurableEquiv targetTree d).symm
      (terminalMeasurableEquiv targetTree d
        ((terminalMeasurableEquiv sourceTree d).symm input)) = _
  exact MeasurableEquiv.symm_apply_apply _ _

/-- Every current cell, including one decided after an atom-free refinement,
has exactly the same original-variable readback after transport. -/
theorem terminalCell_transport (sourceTree targetTree : CutTree data wf)
    (cell : Set (WholeCutCoordinates d targetTree)) :
    terminalCell d sourceTree
        (terminalCoordinateTransport d sourceTree targetTree ⁻¹' cell) =
      terminalCell d targetTree cell := by
  ext state
  change terminalCoordinateTransport d sourceTree targetTree
      (terminalMeasurableEquiv sourceTree d state) ∈ cell ↔
    terminalMeasurableEquiv targetTree d state ∈ cell
  rw [terminalCoordinateTransport_chart]

/-- Finite partitions remain finite partitions under the actual transport. -/
theorem splitWellFormed_terminalCoordinateTransport
    (sourceTree targetTree : CutTree data wf) {n : ℕ}
    (cells : Fin n → Set (WholeCutCoordinates d targetTree))
    (hwf : SplitWellFormed cells) :
    SplitWellFormed (fun j =>
      terminalCoordinateTransport d sourceTree targetTree ⁻¹' cells j) := by
  intro input
  exact hwf (terminalCoordinateTransport d sourceTree targetTree input)

/-- A splitting of the simultaneous whole-cut output is read on its scheduled
output without dropping any empty-edge coordinate. -/
theorem terminalCell_cutAll_on_graftAll (tree : CutTree data wf)
    (A : Finset data.incidence.Atom)
    (cell : Set (WholeCutCoordinates d (cutAll tree A))) :
    terminalCell d (graftAll tree A)
        (terminalCoordinateTransport d (graftAll tree A) (cutAll tree A) ⁻¹' cell) =
      terminalCell d (cutAll tree A) cell :=
  terminalCell_transport d _ _ cell

/-- Reverse readback for an arbitrary cell decided after a leaf refinement.
This includes redundant cuts of atom-free leaves, with no event-descent
assumption. -/
theorem terminalCell_refinement_on_original (tree : CutTree data wf)
    (leaf : LeafIndex tree) (A : Finset data.incidence.Atom)
    (cell : Set (WholeCutCoordinates d (graftLeaf tree leaf A))) :
    terminalCell d tree
        (terminalCoordinateTransport d tree (graftLeaf tree leaf A) ⁻¹' cell) =
      terminalCell d (graftLeaf tree leaf A) cell :=
  terminalCell_transport d _ _ cell

section Measures

variable (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
  (radialProfiles : data.incidence.Atom → ℝ → ℝ)
  (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
  (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
  (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
  (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
  (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
  (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)

/-- Both actual ordered realizations induce the same joint measure on the
complete source coordinates.  No terminal-order bijection is asserted. -/
theorem terminalDistributionMeasure_same_source
    (sourceTree targetTree : CutTree data wf) :
    terminalDistributionMeasure sourceTree schedule presentations hd hepsilon
        vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass =
      terminalDistributionMeasure targetTree schedule presentations hd hepsilon
        vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass := by
  rw [terminalDistributionMeasure_eq_original, terminalDistributionMeasure_eq_original]

/-- Arbitrary nonnegative observables of the target's complete terminal state
have the same integral after actual-coordinate transport. -/
theorem lintegral_terminalCoordinateTransport
    (sourceTree targetTree : CutTree data wf)
    (Q : WholeCutCoordinates d targetTree → ℝ≥0∞) :
    (∫⁻ joint, Q (terminalCoordinateTransport d sourceTree targetTree
        (terminalMeasurableEquiv sourceTree d joint.1))
      ∂terminalDistributionMeasure sourceTree schedule presentations hd hepsilon
        vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass) =
      ∫⁻ joint, Q (terminalMeasurableEquiv targetTree d joint.1)
        ∂terminalDistributionMeasure targetTree schedule presentations hd hepsilon
          vectorProfiles radialProfiles vectorNonnegative radialNonnegative
          vectorCompact radialCompact vectorMass radialMass := by
  rw [terminalDistributionMeasure_eq_original, terminalDistributionMeasure_eq_original]
  apply lintegral_congr
  intro joint
  rw [terminalCoordinateTransport_chart]

end Measures

namespace CutStaged

/-- One whole-molecule cut, followed by any cutting/splitting continuation.
The cut's block schedule retains the existing hierarchical chronology. -/
def wholeCutThen (tree : CutTree data wf) (A : Finset data.incidence.Atom)
    (next : CutStaged d (graftAll tree A)) : CutStaged d tree := by
  refine thenCut (cutDown A (blocks tree).length tree le_rfl)
    (noSplit_cutDown A _ tree le_rfl) ?_
  simpa only [finalTree_cutDown_all] using next

/-- A whole cut followed by an arbitrary measurable splitting of the actual
simultaneous output, then arbitrary branch continuations.  The cells are
transported through full actual charts, so this also covers empty-edge events.
Repeated uses allow splitting between any successive whole cuts. -/
def wholeCutThenSplit (tree : CutTree data wf) (A : Finset data.incidence.Atom)
    (n : ℕ) (cells : Fin n → Set (WholeCutCoordinates d (cutAll tree A)))
    (hwf : SplitWellFormed cells) (hmeas : ∀ j, MeasurableSet (cells j))
    (next : Fin n → CutStaged d (graftAll tree A)) : CutStaged d tree :=
  wholeCutThen d tree A
    (.split n
      (fun j => terminalCoordinateTransport d (graftAll tree A) (cutAll tree A) ⁻¹' cells j)
      (splitWellFormed_terminalCoordinateTransport d _ _ cells hwf)
      (fun j => (hmeas j).preimage
        (terminalCoordinateTransport d (graftAll tree A) (cutAll tree A)).measurable)
      next)

end CutStaged

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
