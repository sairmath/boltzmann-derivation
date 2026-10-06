module

public import Boltzmann.Molecule.Section14ZeroOrderDynamics
public import Boltzmann.Molecule.Definition73AssembledGeneralAssociatedReduction

/-!
# The actual prescribed zero-order trajectory reduces to the original molecule

Use the existing complete assembled associated-reduction theorem, with
the literal empty atom carrier. Every original line path is its actual
empty edge, so the assembly equals the proved one-particle prescribed
free trajectory at every time. This supplies the original physical
reduction indicator; no reduction or indicator identity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical HardSphere
noncomputable section

/-- The original associated reduction certificate exists for every actual
prescribed initial configuration at order zero. All original molecule
carriers and the local-clock convention of Definition 3.22 are retained. -/
theorem section14_zeroOrder_prescribed_reduction
    {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (exactT : MoleculeData.ExactIsTRepresentative parameters M)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (atoms : M.data.incidence.atomCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    {tau : PositiveLayerWidth} {fA : ApproximateOneParticleDensity d}
    (realization : AssociatedIntegralRealization d epsilon tau fA M)
    (initial : Configuration d M.data.incidence.lineCount) :
    Nonempty (AssociatedTopologicalReduction M.data epsilon (realization.flow.trajectory initial) tau.val) := by
  letI : IsEmpty M.data.incidence.Atom := ⟨fun atom => Fin.elim0 (Fin.cast atoms atom.val)⟩
  let labels := realization.flow.dynamics.labels
  let localState : Definition73AllEdgeRealAssociatedVariables d M.data.incidence :=
    (fun edge => initial (labels (M.data.incidence.lineOfEdge edge)), fun _ => 0)
  let origin : ℝ := ((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)
  let state := definition73AllEdgeClockOriginMeasurableEquiv origin localState
  let presentations : M.data.incidence.Definition73AtomBranchPresentationFamily := fun atom => isEmptyElim atom
  have regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon :=
    fun atom => isEmptyElim atom
  have domain : state.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau := by
    constructor
    · intro atom
      exact isEmptyElim atom
    · intro parent child related
      exact isEmptyElim parent
  have injective : Function.Injective state.2 := fun atom => isEmptyElim atom
  have reduction : AssociatedTopologicalReduction M.data epsilon
      (M.wellFormed.linePathWellFormed.definition73AssembledTrajectory labels localState.1 localState.2)
        tau.val := by
    simpa only [state, origin, MeasurableEquiv.symm_apply_apply] using
      M.wellFormed.definition73AssembledGeneralAssociatedReduction hd realization.lowestLayerPositive
        labels presentations tau positive state regular domain injective
  have emptyLine (line : M.data.incidence.Line) :
      M.data.incidence.edgeForm (M.wellFormed.lineEndWellFormed.bottomEndOf line).val = .emptyEnd := by
    rcases M.wellFormed.linePathWellFormed.formsPath line with empty | ⟨_, _, atom, _⟩
    · exact empty.1
    · exact isEmptyElim atom
  have trajectory : M.wellFormed.linePathWellFormed.definition73AssembledTrajectory
      labels localState.1 localState.2 = realization.flow.trajectory initial := by
    funext time particle
    obtain ⟨line, rfl⟩ := labels.surjective particle
    rw [M.wellFormed.linePathWellFormed.definition73AssembledTrajectory_line,
      M.wellFormed.linePathWellFormed.definition73LinePhasePath_of_empty line (emptyLine line),
      section14_zeroOrder_prescribed_trajectory exactT rhoZero atoms realization]
    change Kinetic.freeTransport (time : ℝ)
      (initial (labels (M.data.incidence.lineOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf line).val))) = _
    rw [M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
  exact ⟨trajectory ▸ reduction⟩

/-- The literal equation-(3.8) indicator for the actual supplied physical
realization equals one at every zero-order initial configuration. -/
theorem section14_zeroOrder_reductionIndicator_eq_one
    {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (exactT : MoleculeData.ExactIsTRepresentative parameters M)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (atoms : M.data.incidence.atomCount = 0)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    {tau : PositiveLayerWidth} {fA : ApproximateOneParticleDensity d}
    (realization : AssociatedIntegralRealization d epsilon tau fA M)
    (initial : Configuration d M.data.incidence.lineCount) :
    moleculeReductionIndicator realization.flow realization.reducesToM initial = 1 := by
  apply (moleculeReductionIndicator_eq_one_iff realization.flow realization.reducesToM initial).mpr
  exact section14_zeroOrder_prescribed_reduction exactT rhoZero atoms hd positive realization initial

end
end Boltzmann.Molecule
