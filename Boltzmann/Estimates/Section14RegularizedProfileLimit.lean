module

public import Boltzmann.Molecule.Section14SingleRootProfileLimit
public import Boltzmann.Estimates.Section14RegularizedDensityIdentity

/-!
# Original single-root profiles target the actual regularized density

The original paper boundary has one literal fixed top; regularization has
additional copied fixed tops. Apply the proved single-root profile limit
on the ORIGINAL boundary and use the existing every-root density identity
to target the actual regularized density. The original epsilon factor,
inverse free transport and full Q remain. This is the original-source
limit input for (14.28)/P6.1, not a profile limit on independently varied
copied fixed ends or a native terminal-composition theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory Filter Kinetic
open ActualProfileCutTree ActualTerminalClassStarSource Section14SingleRootProfileLimit
open scoped ENNReal Topology

noncomputable section

/-- The actual normalized regularized density, at EVERY supplied phase,
is the limit of explicit original-boundary masked profiles with the same Q. -/
theorem section14_regularized_density_profile_limit
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) {d : ℕ} (hd : 0 < d)
    (tree : CutTree (M.section14RootBoundary uniqueRoot connected hasAtom).data
      (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed)
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (original : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence → ℝ)
    (hQ : Continuous Q) (compactQ : HasCompactSupport Q) (nonnegativeQ : ∀ state, 0 ≤ Q state)
    (phase : PhasePoint d) :
    let B := M.section14RootBoundary uniqueRoot connected hasAtom
    let state := fun input : RootBlocks tree d × Definition73RealAtomTimes B.data.incidence =>
      (allEdgeReader tree d (fun _ => freeTransport (-query) phase) (rootBlockReader tree d input.1), input.2)
    let pairing := fun scale : ℝ =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d B.data.incidence epsilon) *
        ∫⁻ input, definition73AllEdgeProfileFluxProduct original epsilon
          (canonicalProfiles tree d original scale) (state input) * ENNReal.ofReal (Q (state input))
          ∂(rootBlockMeasure tree d).prod (volume : Measure (Definition73RealAtomTimes B.data.incidence))
    (∀ scale : ℝ, 0 < scale → pairing scale < ⊤) ∧
      Tendsto pairing atTop
        (𝓝 (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original
          epsilon query (fun state => ENNReal.ofReal (Q state)) phase)) := by
  intro B state pairing
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  have onlyRoot (edge : Definition73FixedEdge B.data.incidence) : edge.val = root.val.val :=
    M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom edge.val
      ((B.data.incidence.mem_fixedEndEdges edge.val).mp edge.property)
  obtain ⟨finite, limit⟩ := finite_and_tendsto_singleRoot_profile tree schedule original hd positive
    root onlyRoot (freeTransport (-query) phase) Q hQ compactQ nonnegativeQ
  refine ⟨fun scale positiveScale => ?_, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finite scale positiveScale)
  · rw [M.section14RegularizedRetainedDensity_eq_original uniqueRoot connected hasAtom schedule original
      positive query (fun input => ENNReal.ofReal (Q input)) hQ.measurable.ennreal_ofReal phase]
    exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _).comp limit

end
end Boltzmann.Molecule.LabeledMolecule
