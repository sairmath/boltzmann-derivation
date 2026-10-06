module

public import Boltzmann.Molecule.ActualBottomTerminalAngularConsumer
public import Boltzmann.Molecule.NormalizedTerminalUpdateIntegral
public import Boltzmann.Molecule.FiniteDependentAngularExtraction
public import Boltzmann.Molecule.ActualNormalThreeAngularChart

/-!
# One actual normalized angular step through the retained prefix

The chosen whole-{3} terminal family is fixed before all analytic inputs.
Its literal angular update and single flux read the SAME current terminal
boundary. The existing normalized kernels retain every other coordinate,
the entire original fixed tuple, and the full continuation in its order.

Only the independent time/sphere/velocity integral moves across the prefix,
using the existing finite dependent angular-extraction theorem. No local
kernel is permuted and no flux is evaluated prematurely at the initial
state. This is a single selected substitution, not multiple extraction,
arbitrary mixed source coverage, (9.66), Proposition 8.18 or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalizedBottomAngularPrefix

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalBoundaryCausality ActualTerminalBoundaryMeasurability
open RetainedFixedBottomDisintegration RetainedBottomStarFiber
open RetainedBottomTerminalLocalLaws NormalizedTerminalUpdateIntegral
open ActualBottomTerminalAngularConsumer ActualNormalThreeAngularChart
open FiniteDependentUpdateIntegral FiniteDependentAngularExtraction
open scoped ENNReal InnerProductSpace

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree)

/-- The single incoming flux at the actual CURRENT selected-terminal anchor.
The first fixed-bottom edge will be supplied by the derived geometry. -/
def terminalAngularFlux
    (first : FixedBottomEdge (terminalData tree terminal).incidence) {d : ℕ}
    (point : AngularVariables d ×
      (Definition73FixedPhaseConfiguration d data.incidence ×
        ((part : TerminalComponent tree) →
          Definition73RealAssociatedVariables d (terminalData tree part).incidence))) : ℝ≥0∞ :=
  let fixed := allFixedToFixedBottom d (terminalData tree terminal).incidence
    (terminalFixedParameters tree d point.2.1 point.2.2 terminal)
  ENNReal.ofReal (-min
    (⟪(fixed first).2 - point.1.2.2, (point.1.2.1 : Velocity d)⟫_ℝ) 0)

/-- Literal angular raw update, STAR/time readout and coordinateUpdate on
the SAME complete current tuple. The external fixed input is unchanged. -/
def terminalAngularUpdate
    (one : (terminalData tree terminal).incidence.atomCount = 1)
    (chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (first : FixedBottomEdge (terminalData tree terminal).incidence) {d : ℕ}
    (epsilon : ℝ)
    (point : AngularVariables d ×
      (Definition73FixedPhaseConfiguration d data.incidence ×
        ((part : TerminalComponent tree) →
          Definition73RealAssociatedVariables d (terminalData tree part).incidence))) :
    Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence) :=
  let M := (terminalData tree terminal).incidence
  let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let fixed := allFixedToFixedBottom d M
    (terminalFixedParameters tree d point.2.1 point.2.2 terminal)
  let z₁ := fixed first
  let second : PhasePoint d :=
    (z₁.1 + point.1.1 • (z₁.2 - point.1.2.2) -
      epsilon • (point.1.2.1 : Velocity d), point.1.2.2)
  let raw := (chosen atom).updateAllEdgePhaseTimeState
    (definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => second)))
    (definition73SerialOutput (M.atomKind atom) epsilon (point.1.1, (z₁, second)), point.1.1)
  coordinateUpdate terminal point.2 (definition73RestrictStarPhase d M raw.1, raw.2)

private theorem measurable_terminalAngularFlux_update
    (one : (terminalData tree terminal).incidence.atomCount = 1)
    (chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (first : FixedBottomEdge (terminalData tree terminal).incidence)
    {d : ℕ} (epsilon : ℝ) :
    Measurable (terminalAngularFlux tree terminal (d := d) first) ∧
      Measurable (terminalAngularUpdate tree terminal one chosen first (d := d) epsilon) := by
  let M := (terminalData tree terminal).incidence
  let Input := AngularVariables d ×
    (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence))
  let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let boundary : Input → FixedBottomPhase d M := fun point =>
    allFixedToFixedBottom d M (terminalFixedParameters tree d point.2.1 point.2.2 terminal)
  let anchor : Input → PhasePoint d := fun point => boundary point first
  let second : Input → PhasePoint d := fun point =>
    ((anchor point).1 + point.1.1 • ((anchor point).2 - point.1.2.2) -
      epsilon • (point.1.2.1 : Velocity d), point.1.2.2)
  have hBoundary : Measurable boundary :=
    (measurable_allFixedToFixedBottom d M).comp
      ((measurable_terminalFixedParameters_apply tree d terminal).comp measurable_snd)
  have hAnchor : Measurable anchor := (measurable_pi_apply first).comp hBoundary
  have hTime : Measurable (fun point : Input => point.1.1) := measurable_fst.fst
  have hVelocity : Measurable (fun point : Input => point.1.2.2) := measurable_fst.snd.snd
  have hNormal : Measurable (fun point : Input => (point.1.2.1 : Velocity d)) :=
    measurable_subtype_coe.comp measurable_fst.snd.fst
  have hRelative : Measurable (fun point : Input => (anchor point).2 - point.1.2.2) :=
    hAnchor.snd.sub hVelocity
  have hSecond : Measurable second :=
    ((hAnchor.fst.add (hTime.smul hRelative)).sub (hNormal.const_smul epsilon)).prodMk hVelocity
  have hFlux : Measurable (terminalAngularFlux tree terminal (d := d) first) :=
    ENNReal.measurable_ofReal.comp ((hRelative.inner hNormal).min measurable_const).neg
  have hSeed : Measurable (fun point : Input =>
      definition73BottomSeed ((bottomSplit d M).symm
        (boundary point, fun _ : ComplementBottomEdge M => second point))) :=
    measurable_definition73BottomSeed.comp
      ((bottomSplit d M).symm.measurable.comp
        (hBoundary.prodMk (measurable_pi_lambda _ fun _ => hSecond)))
  have hSerial : Measurable (fun point : Input =>
      definition73SerialOutput (M.atomKind atom) epsilon
        (point.1.1, (anchor point, second point))) :=
    (continuous_definition73SerialOutput (M.atomKind atom) epsilon).measurable.comp
      (hTime.prodMk (hAnchor.prodMk hSecond))
  have hRaw : Measurable (fun point : Input =>
      (chosen atom).updateAllEdgePhaseTimeState
        (definition73BottomSeed ((bottomSplit d M).symm
          (boundary point, fun _ : ComplementBottomEdge M => second point)))
        (definition73SerialOutput (M.atomKind atom) epsilon
          (point.1.1, (anchor point, second point)), point.1.1)) :=
    (chosen atom).measurable_updateAllEdgePhaseTimeState.comp
      (hSeed.prodMk (hSerial.prodMk hTime))
  refine ⟨hFlux, ?_⟩
  exact (measurable_coordinateUpdate terminal).comp
    (measurable_snd.prodMk
      (((measurable_definition73RestrictStarPhase d M).comp hRaw.fst).prodMk hRaw.snd))

/-- Read the existing angular product in the exact time/normal/velocity order. -/
private theorem lintegral_angularProduct {d : ℕ}
    (F : AngularVariables d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ theta, F theta ∂angularMeasure d) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (time, (omega, velocity)) ∂volume ∂HardSphere.collisionSphereMeasure d := by
  unfold angularMeasure
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro time
  exact lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable

/-- Choose the actual family before every analytic input, then extract only
the selected independent angular parameters across ANY retained prefix.
The flux and selected update remain inside that prefix's complete current
state, and the normalized rest remains in its exact original order. -/
theorem exists_terminal_normalized_angular_prefix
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
          (before rest : List (TerminalComponent tree))
          (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
            ((part : TerminalComponent tree) →
              Definition73RealAssociatedVariables d (terminalData tree part).incidence)) → ℝ≥0∞),
          Measurable Q →
          ∀ (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
            (inputs : (part : TerminalComponent tree) →
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
          let first : FixedBottomEdge (terminalData tree terminal).incidence :=
            ⟨⟨(chosen atom).bottomEdgeAtSlot 0,
              (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
          let K := normalizedRetainedTerminalConfigurationKernel tree d inherited epsilon
          orderedUpdateIntegral K (before ++ terminal :: rest) Q (originalFixed, inputs) =
            ∫⁻ theta, orderedUpdateIntegral K before
              (fun current => terminalAngularFlux tree terminal first (theta, current) *
                orderedUpdateIntegral K rest Q
                  (terminalAngularUpdate tree terminal one chosen first epsilon (theta, current)))
              (originalFixed, inputs) ∂angularMeasure d := by
  obtain ⟨one, chosen, bottom_shape, fixed_shape, headLaw⟩ :=
    exists_terminal_normalized_angular_update tree small noEmpty fixedAreBottom terminal wholeThree
  refine ⟨one, chosen, bottom_shape, fixed_shape, ?_⟩
  intro d hd inherited epsilon he before rest Q hQ originalFixed inputs
  let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let first : FixedBottomEdge (terminalData tree terminal).incidence :=
    ⟨⟨(chosen atom).bottomEdgeAtSlot 0,
      (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
  let K := normalizedRetainedTerminalConfigurationKernel tree d inherited epsilon
  let Config := Definition73FixedPhaseConfiguration d data.incidence ×
    ((part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
  let H : AngularVariables d × Config → ℝ≥0∞ := fun point =>
    terminalAngularFlux tree terminal first point *
      orderedUpdateIntegral K rest Q
        (terminalAngularUpdate tree terminal one chosen first epsilon point)
  letI : ∀ part : TerminalComponent tree, IsSFiniteKernel (K part) :=
    fun part => isSFiniteKernel_normalizedRetainedTerminalConfigurationKernel
      tree d inherited epsilon part
  have hRest : Measurable (orderedUpdateIntegral K rest Q) :=
    measurable_orderedUpdateIntegral K rest hQ
  have hData := measurable_terminalAngularFlux_update tree terminal one chosen first (d := d) epsilon
  have hH : Measurable H := hData.1.mul (hRest.comp hData.2)
  have localLaw (current : Config) :
      orderedUpdateIntegral K (terminal :: rest) Q current =
        ∫⁻ theta, H (theta, current) ∂angularMeasure d := by
    have source := headLaw d hd inherited epsilon he []
      (orderedUpdateIntegral K rest Q) hRest current.1 current.2
    have hSlice : Measurable (fun theta : AngularVariables d => H (theta, current)) :=
      hH.comp (measurable_id.prodMk measurable_const)
    calc
      _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (terminalData tree terminal).incidence epsilon) *
          orderedUpdateIntegral (retainedTerminalConfigurationKernel tree d inherited epsilon)
            [terminal] (orderedUpdateIntegral K rest Q) current := by
        simp only [orderedUpdateIntegral, K, normalizedRetainedTerminalConfigurationKernel_apply,
          lintegral_smul_measure, smul_eq_mul]
      _ = ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          H ((time, (omega, velocity)), current)
          ∂volume ∂HardSphere.collisionSphereMeasure d := by
        simpa only [H, terminalAngularFlux, terminalAngularUpdate, first, atom,
          orderedUpdateIntegral] using source
      _ = _ := (lintegral_angularProduct _ hSlice).symm
  change orderedUpdateIntegral K (before ++ terminal :: rest) Q (originalFixed, inputs) =
    ∫⁻ theta, orderedUpdateIntegral K before (fun current => H (theta, current))
      (originalFixed, inputs) ∂angularMeasure d
  rw [orderedUpdateIntegral_append]
  rw [show orderedUpdateIntegral K (terminal :: rest) Q =
    (fun current => ∫⁻ theta, H (theta, current) ∂angularMeasure d) from funext localLaw]
  exact orderedUpdateIntegral_lintegral K before (angularMeasure d) hH (originalFixed, inputs)

end

end Boltzmann.Molecule.ActualNormalizedBottomAngularPrefix
