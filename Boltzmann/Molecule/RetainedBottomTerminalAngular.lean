module

public import Boltzmann.Molecule.RetainedBottomTerminalLocalLaws
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular

/-!
# The actual current bottom terminal law in angular coordinates

Locked printed (9.65)--(9.66): first change the literal inherited family to
the chosen anchored family using an EVERY-fixed source equality. Then apply
the existing angular formula to the complete STAR/time continuation. The
same current terminalFixedParameters, all real clocks, original local epsilon
factor and single incoming flux remain. No joint-to-fiber argument, image
sigma-finiteness, finite test support or factorization of the test is used.

The structural whole-{3} consumer must derive one/bottom_shape/fixed_shape;
these are not a replacement source-identity assumption. General mixed source
coverage and extraction of multiple selected operators are separate steps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedBottomTerminalAngular

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality
open RetainedFixedBottomDisintegration RetainedBottomTerminalLocalLaws RetainedBottomStarFiber
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Equality of the independently defined retained laws at every supplied
fixed tuple, with both construction choices changed on the SAME carriers. -/
theorem retainedFixedBottomKernel_eq_of_choices
    {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (first second : M.Definition73AtomLinearization)
    (firstPresentations secondPresentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    retainedFixedBottomKernel (d := d) first firstPresentations epsilon =
      retainedFixedBottomKernel second secondPresentations epsilon := by
  unfold retainedFixedBottomKernel
  rw [first.definition73RawBottomBoundaryKernel_eq_of_choices second hpath
    firstPresentations secondPresentations epsilon]

/-- The existing CURRENT-configuration terminal kernel, normalized by its
own original epsilon factor, is exactly the time/normal/velocity integral.
The full measurable continuation is retained after the actual STAR map. -/
theorem lintegral_configurationKernel_normalized_angular
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    {d : ℕ} (hd : 0 < d)
    (inherited : data.incidence.Definition73AtomBranchPresentationFamily)
    (chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (one : (terminalData tree terminal).incidence.atomCount = 1)
    (bottom_shape : ∀ edge : (terminalData tree terminal).incidence.Edge,
      (terminalData tree terminal).incidence.IsBottomEnd edge ↔
        edge = (chosen ((terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
        edge = (chosen ((terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : (terminalData tree terminal).incidence.Edge,
      edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔
        edge = (chosen ((terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    {Q : Definition73RealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let M := (terminalData tree terminal).incidence
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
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
      (∫⁻ state, Q state
        ∂retainedTerminalConfigurationKernel tree d inherited epsilon terminal
          (originalFixed, inputs)) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
          Q ((fun raw : Definition73AllEdgeRealAssociatedVariables d M =>
            (definition73RestrictStarPhase d M raw.1, raw.2))
            ((chosen atom).updateAllEdgePhaseTimeState
            (seed (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))
            (definition73SerialOutput (M.atomKind atom) epsilon
              (time, (z₁,
                (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))), time)))
        ∂volume ∂HardSphere.collisionSphereMeasure d := by
  dsimp only
  rw [retainedTerminalConfigurationKernel_apply, retainedTerminalLocalKernel_apply]
  have hmap : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      (terminalData tree terminal).incidence =>
      (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1,
        state.2)) :=
    ((measurable_definition73RestrictStarPhase d (terminalData tree terminal).incidence).comp
      measurable_fst).prodMk measurable_snd
  rw [lintegral_map hQ hmap,
    retainedFixedBottomKernel_eq_of_choices
      (terminalWellFormed tree terminal).linePathWellFormed
      (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
      (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
      (terminalPresentations tree inherited terminal) chosen epsilon]
  exact ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
    hd (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    (terminalWellFormed tree terminal).linePathWellFormed chosen one
    bottom_shape fixed_shape he
    (allFixedToFixedBottom d (terminalData tree terminal).incidence
      (terminalFixedParameters tree d originalFixed inputs terminal)) (hQ.comp hmap)

end

end Boltzmann.Molecule.RetainedBottomTerminalAngular
