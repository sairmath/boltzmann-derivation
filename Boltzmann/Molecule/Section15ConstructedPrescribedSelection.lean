module

public import Boltzmann.HardSphere.AlexanderFiniteCanonicalSelection
public import Boltzmann.Molecule.Section15PrescribedSelectedAssembly

/-!
# Actual prescribed assembly selection without a finite-existence premise

The established Chapter-4 construction supplies ordinary AE existence
with finite collisions for the SAME computed history governing rule.
The existing pointwise assembled certificate makes its OWN initial point
good for the canonical selector. Existing finite-history uniqueness and
associated-reduction transport then apply unchanged.

The exact inverse-clock source assembly, normalized original particles,
complete regular state and strict original domain remain. There is no
supplied AE-existence, selected trajectory, prefix matching or reduction
premise. The rule is the computed history Boolean: identification with the
legacy Definition-3.17 oracle and the original physical indicator, mixed
all-O deletion transport and the printed (7.8) sign remain separate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed
open Classical HardSphere MeasureTheory
open scoped NNReal
noncomputable section

/-- The actual finite selector recovers the complete original all-C
assembly, its existing associated reduction, and every raw flow value.
Its ordinary AE existence input is supplied by the established dynamics. -/
theorem section15ConstructedPrescribedSelection_assembled
    {data : MoleculeData} {d : ℕ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (allC : data.IsCMolecule)
    (regularState : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (injective : Function.Injective state.2) :
    let origin := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
    let gamma := wf.linePathWellFormed.definition73AssembledTrajectory
      labels shifted.1 shifted.2
    let selection := alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning labels)
    ∃ outside : gamma 0 ∉ selection.exceptional,
      (selection.certificate (gamma 0) outside).trajectory = gamma ∧
      reducesByAssociatedTopologicalReductionCertificate d data epsilon tau
        (selection.certificate (gamma 0) outside).trajectory ∧
      ∀ (fallback : ℝ≥0 → Configuration d data.incidence.lineCount →
          Configuration d data.incidence.lineCount) (query : ℝ≥0),
        selection.flowMapWithFallback fallback query (gamma 0) = gamma query := by
  dsimp only
  let input := ae_exists_finite_modifiedDynamicsCertificate dimension positive
    (section15PrescribedHistoryGoverning labels)
  have outside := wf.section15PrescribedSelectedAssembly_initial_not_mem
    dimension lowest labels presentations tau positive state allC regularState domain injective input
  refine ⟨outside, ?_, ?_, ?_⟩
  · exact wf.section15PrescribedSelectedAssembly_trajectory
      dimension lowest labels presentations tau positive state allC regularState domain injective input
  · exact wf.section15PrescribedSelectedAssembly_reduces
      dimension lowest labels presentations tau positive state allC regularState domain injective input
  · exact wf.section15PrescribedSelectedAssembly_flowMapWithFallback
      dimension lowest labels presentations tau positive state allC regularState domain injective input

end
end Boltzmann.Molecule.MoleculeData.WellFormed
