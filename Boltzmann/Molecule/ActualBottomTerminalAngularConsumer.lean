module

public import Boltzmann.Molecule.ActualBottomTerminalGeometry
public import Boltzmann.Molecule.RetainedBottomTerminalAngular
public import Boltzmann.Molecule.Definition818FiniteDependentUpdateIntegral

/-!
# An actual whole-{3} bottom terminal inside the complete continuation

The actual small bottom tree and the terminal's whole-{3} predicate produce
one anchored presentation family BEFORE any dimension, epsilon, inherited
family, current configuration, order or test is chosen. Its full bottom and
fixed carriers are derived geometry, not source or matching premises.

The selected head step is replaced by the literal time/normal/velocity
integral, including its single incoming flux and local epsilon factor. The
entire remaining dependent update word acts on the SAME whole Q after the
actual coordinateUpdate. Its measurability follows from the existing
s-finite configuration laws; it is not a new continuation hypothesis.

This is one exact normalized substitution, not extraction through a prefix,
multiple selected operators, a global epsilon-factor redistribution, or a
new source theorem for arbitrary trees. No component or clock is discarded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomTerminalAngularConsumer

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalBoundaryCausality
open RetainedFixedBottomDisintegration RetainedBottomStarFiber
open RetainedBottomTerminalLocalLaws RetainedBottomTerminalAngular
open ActualBottomTerminalGeometry FiniteDependentUpdateIntegral
open scoped ENNReal InnerProductSpace

noncomputable section

/-- A genuine selected terminal admits one fixed anchored family for every
measurable complete continuation. All later updates, including repetitions,
see the actual updated full tuple and keep the original external fixed input. -/
theorem exists_terminal_normalized_angular_update
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (terminal : TerminalComponent tree)
    (wholeThree : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ one : (terminalData tree terminal).incidence.atomCount = 1,
      let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
        (Fin.cast one.symm (0 : Fin 1))
      ∃ chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily,
        ∃ bottom_shape : ∀ edge : (terminalData tree terminal).incidence.Edge,
          (terminalData tree terminal).incidence.IsBottomEnd edge ↔
            edge = (chosen atom).bottomEdgeAtSlot 0 ∨
              edge = (chosen atom).bottomEdgeAtSlot 1,
        ∃ fixed_shape : ∀ edge : (terminalData tree terminal).incidence.Edge,
          edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔
            edge = (chosen atom).bottomEdgeAtSlot 0,
        ∀ (d : ℕ) (_hd : 0 < d)
          (inherited : data.incidence.Definition73AtomBranchPresentationFamily)
          (epsilon : ℝ) (_he : 0 < epsilon)
          (rest : List (TerminalComponent tree))
          (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
            ((part : TerminalComponent tree) →
              Definition73RealAssociatedVariables d (terminalData tree part).incidence)) → ℝ≥0∞),
          Measurable Q →
          ∀ (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
            (inputs : (part : TerminalComponent tree) →
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
          let M := (terminalData tree terminal).incidence
          let fixed := allFixedToFixedBottom d M
            (terminalFixedParameters tree d originalFixed inputs terminal)
          let first : FixedBottomEdge M :=
            ⟨⟨(chosen atom).bottomEdgeAtSlot 0,
              (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
          let z₁ := fixed first
          let seed := fun second : PhasePoint d =>
            definition73BottomSeed ((bottomSplit d M).symm
              (fixed, fun _ : ComplementBottomEdge M => second))
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
            orderedUpdateIntegral
              (retainedTerminalConfigurationKernel tree d inherited epsilon)
              (terminal :: rest) Q (originalFixed, inputs) =
            ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
              ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
                orderedUpdateIntegral
                  (retainedTerminalConfigurationKernel tree d inherited epsilon) rest Q
                  (coordinateUpdate terminal (originalFixed, inputs)
                    ((fun raw : Definition73AllEdgeRealAssociatedVariables d M =>
                      (definition73RestrictStarPhase d M raw.1, raw.2))
                      ((chosen atom).updateAllEdgePhaseTimeState
                        (seed (z₁.1 + time • (z₁.2 - v₂) -
                          epsilon • (omega : Velocity d), v₂))
                        (definition73SerialOutput (M.atomKind atom) epsilon
                          (time, (z₁,
                            (z₁.1 + time • (z₁.2 - v₂) -
                              epsilon • (omega : Velocity d), v₂))), time))))
              ∂volume ∂HardSphere.collisionSphereMeasure d := by
  obtain ⟨one, chosen, bottom_shape, fixed_shape⟩ :=
    exists_terminal_bottom_anchored_family tree small noEmpty fixedAreBottom terminal wholeThree
  refine ⟨one, chosen, bottom_shape, fixed_shape, ?_⟩
  intro d hd inherited epsilon he rest Q hQ originalFixed inputs
  dsimp only
  let K := retainedTerminalConfigurationKernel tree d inherited epsilon
  letI : ∀ part : TerminalComponent tree, IsSFiniteKernel (K part) :=
    fun part => isSFiniteKernel_retainedTerminalConfigurationKernel
      tree d inherited epsilon part
  have continuation : Measurable
      (fun value : Definition73RealAssociatedVariables d (terminalData tree terminal).incidence =>
        orderedUpdateIntegral K rest Q (coordinateUpdate terminal (originalFixed, inputs) value)) :=
    (measurable_orderedUpdateIntegral K rest hQ).comp
      ((measurable_coordinateUpdate terminal).comp (measurable_const.prodMk measurable_id))
  exact lintegral_configurationKernel_normalized_angular tree terminal hd inherited chosen one
    bottom_shape fixed_shape he originalFixed inputs continuation

end

end Boltzmann.Molecule.ActualBottomTerminalAngularConsumer
