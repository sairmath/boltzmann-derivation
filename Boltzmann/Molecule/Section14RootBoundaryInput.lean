module

public import Boltzmann.Molecule.Section14NativeBinaryClockDomain
public import Boltzmann.Molecule.Section14InputTwist

/-!
# The actual root-boundary decoration keeps the literal (14.1) input

The existing whole time-domain equivalence and bottom-end readers identify
the complete signed input. Reindex both finite products by their original
particle lines; no density factor or empty line is discarded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical
open scoped BigOperators
noncomputable section

/-- The original and paper-decorated inputs agree on the same full state. -/
theorem section14RootBoundary_inputQ (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) {d : ℕ}
    (tau : PositiveLayerWidth) (density : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.section14InputQ tau density state =
      M.data.section14InputQ tau density state := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let boundaryState : Definition73AllEdgeRealAssociatedVariables d B.data.incidence := state
  change B.data.section14InputQ tau density boundaryState = M.data.section14InputQ tau density state
  have domain := M.section14RootBoundary_timeDomain_iff uniqueRoot connected hasAtom tau state.2
  unfold MoleculeData.section14InputQ
  by_cases inside : state.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau
  · have boundaryInside : boundaryState.2 ∈ definition73RealAssociatedTimeDomain B.data.layers tau := domain.mpr inside
    rw [ite_eq_left inside, ite_eq_left boundaryInside]
    rw [← B.wellFormed.lineEndWellFormed.lineEquivBottomEnd.prod_comp,
      ← M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.prod_comp]
    apply Finset.prod_congr rfl
    intro line _
    change density ((state.1 (B.wellFormed.lineEndWellFormed.bottomEndOf line).val).1 +
      (((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) •
      (state.1 (B.wellFormed.lineEndWellFormed.bottomEndOf line).val).2,
      (state.1 (B.wellFormed.lineEndWellFormed.bottomEndOf line).val).2) = _
    rw [(M.section14RootBoundary_end_readers uniqueRoot connected hasAtom line).1]
    rfl
  · have boundaryOutside : boundaryState.2 ∉ definition73RealAssociatedTimeDomain B.data.layers tau :=
      fun member => inside (domain.mp member)
    rw [ite_eq_right inside, ite_eq_right boundaryOutside]

end
end Boltzmann.Molecule.LabeledMolecule
