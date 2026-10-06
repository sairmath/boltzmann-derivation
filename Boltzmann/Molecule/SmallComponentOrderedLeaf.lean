module

public import Boltzmann.Molecule.SoleComponentRetainedSource
public import Boltzmann.Molecule.SoleComponentFixedBoundary
public import Boltzmann.Molecule.Definition818ActualComponentProductCoordinates
public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder
public import Boltzmann.Molecule.Definition818FiniteOrderedJointIntegral

/-!
# The genuine retained zero/one complete-component ordered leaf integral

Every factor is the STAR/time image of its independently defined retained
kernel, on its canonical parent-acyclic schedule and inherited actual fixed
boundary. The test is the same complete original Q through the existing
component coordinate chart and fixed/star inverse chart. No epsilon factor
is inserted per component. The actual leaf order includes all components.

The zero case derives true atom/edge emptiness before using unit Dirac.
The one case uses the literal sole-component source and its own-law STAR
inverse. No sigma-finiteness or finite-mass assumption is imposed on an
image measure. This is a leaf identity, not mixed-cut/tree chronology.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SmallComponentOrderedLeaf

open Classical MeasureTheory
open ComponentRestrictionConstruction SmallSoleComponentIso
open SoleComponentRetainedSource SoleComponentFixedBoundary
open RetainedFixedTopDisintegration RetainedTopStarFiber FixedTopIsoVolume
open NonfullFixedCoordinateTransfer TerminalCutTopCoordinates
open ActualComponentProfileDensity ActualCutTreeFinalComponentOrder
open FiniteOrderedJointIntegral ActualEmptyCutCollapse
open scoped ENNReal

noncomputable section

private theorem sole_component_recovery
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (component : data.incidence.MoleculeComponent) (d : ℕ)
    (fixed : FixedTopPhase d data.incidence)
    (values : ∀ part : data.incidence.MoleculeComponent,
      Definition73RealAssociatedVariables d
        (componentRestrictionData data wf {part}).incidence) :
    ((soleComponentIso data wf small noEmpty component).definition73RealStateMeasurableEquiv d).symm
        ((nonfullFixedCoordinateMeasurableEquiv (d := d)
          (M := (componentRestrictionData data wf {component}).incidence)).symm
          (values component,
            fixedTopToAllFixed (componentRestrictionData data wf {component})
              (soleComponent_fixedEndsAreTop data wf small noEmpty component fixedAreTop)
              (fixedPhaseEquiv (soleComponentIso data wf small noEmpty component) d fixed))) =
      (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm
        ((ActualComponentProductCoordinates.associatedMeasurableEquiv data wf d).symm values,
          fixedTopToAllFixed data fixedAreTop fixed) := by
  let iso := soleComponentIso data wf small noEmpty component
  let input := (ActualComponentProductCoordinates.associatedMeasurableEquiv data wf d).symm values
  have componentInput : associatedRestriction data wf d input component = values component := by
    change (ActualComponentProductCoordinates.associatedMeasurableEquiv data wf d input)
      component = values component
    exact congrArg (fun family => family component)
      ((ActualComponentProductCoordinates.associatedMeasurableEquiv data wf d).apply_symm_apply values)
  apply (iso.definition73RealStateMeasurableEquiv d).injective
  rw [MeasurableEquiv.apply_symm_apply, soleComponentIso_rawState]
  simp only [nonfullFixedCoordinateMeasurableEquiv_symm_apply]
  rw [pullback_glue, soleComponent_allFixedBoundary]
  exact (congrArg
    (fun point : Definition73RealAssociatedVariables d
        (componentRestrictionData data wf {component}).incidence =>
      (definition73GlueFixedPhase d (componentRestrictionData data wf {component}).incidence
        (fixedRestriction data wf d (fixedTopToAllFixed data fixedAreTop fixed) component)
        point.1, point.2)) componentInput).symm

/-- The entire original retained integral on its supplied parent schedule
is the existing ALL-component ordered leaf integral. Each component law
uses its own canonical schedule and SAME inherited boundary and epsilon;
the existing charts reconstruct the SAME full original test Q. -/
theorem lintegral_retained_eq_ordered_components
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (sourceSchedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel
      sourceSchedule wf.linePathWellFormed
      presentations epsilon fixed) =
      orderedLIntegral (terminalEquivFin (.leaf data wf))
        (fun component =>
          (retainedFixedTopKernel
            (canonicalComponentRestrictionRealization wf {component}).targetWellFormed.parentAcyclic.definition73AtomLinearization
            (canonicalComponentRestrictionRealization wf {component}).targetWellFormed.linePathWellFormed
            (componentPresentations data wf presentations component) epsilon
            (fixedPhaseEquiv (soleComponentIso data wf small noEmpty component) d fixed)).map
            (fun state => (definition73RestrictStarPhase d
              (componentRestrictionData data wf {component}).incidence state.1, state.2)))
        (fun values => Q
          ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm
            ((ActualComponentProductCoordinates.associatedMeasurableEquiv data wf d).symm values,
              fixedTopToAllFixed data fixedAreTop fixed))) := by
  let X := fun component : data.incidence.MoleculeComponent =>
    Definition73RealAssociatedVariables d (componentRestrictionData data wf {component}).incidence
  let laws : ∀ component, Measure (X component) := fun component =>
    (retainedFixedTopKernel
      (canonicalComponentRestrictionRealization wf {component}).targetWellFormed.parentAcyclic.definition73AtomLinearization
      (canonicalComponentRestrictionRealization wf {component}).targetWellFormed.linePathWellFormed
      (componentPresentations data wf presentations component) epsilon
      (fixedPhaseEquiv (soleComponentIso data wf small noEmpty component) d fixed)).map
      (fun state => (definition73RestrictStarPhase d
        (componentRestrictionData data wf {component}).incidence state.1, state.2))
  let restore := fun values : ∀ component, X component =>
    (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm
      ((ActualComponentProductCoordinates.associatedMeasurableEquiv data wf d).symm values,
        fixedTopToAllFixed data fixedAreTop fixed)
  change (∫⁻ state, Q state ∂retainedFixedTopKernel
      sourceSchedule wf.linePathWellFormed
      presentations epsilon fixed) =
    orderedLIntegral (terminalEquivFin (.leaf data wf)) laws (fun values => Q (restore values))
  have anyOrder : ∀ (n : ℕ) (order : data.incidence.MoleculeComponent ≃ Fin n), n ≤ 1 →
      (∫⁻ state, Q state ∂retainedFixedTopKernel
        sourceSchedule wf.linePathWellFormed
        presentations epsilon fixed) =
      orderedLIntegral order laws (fun values => Q (restore values)) := by
    intro n order bound
    cases n with
    | zero =>
        letI : IsEmpty data.incidence.MoleculeComponent :=
          ⟨fun component => Fin.elim0 (order component)⟩
        letI : IsEmpty data.incidence.Atom := ⟨fun atom =>
          isEmptyElim (data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom)⟩
        have zero : data.incidence.atomCount = 0 := by
          simpa only [Identity.card] using (Fintype.card_eq_zero (α := data.incidence.Atom))
        letI := isEmpty_edges_of_zero_atoms_noEmpty data wf zero noEmpty
        let values : ∀ component, X component := fun component => isEmptyElim component
        rw [retainedFixedTopKernel_eq_dirac_of_zero_atoms_noEmpty data wf zero noEmpty d
          sourceSchedule presentations epsilon fixed (restore values)]
        rw [lintegral_dirac' _ hQ]
        unfold orderedLIntegral finIteratedLIntegral
        apply congrArg Q
        apply congrArg restore
        funext component
        exact isEmptyElim component
    | succ n =>
        have zero : n = 0 := by omega
        subst n
        let component := order.symm (0 : Fin 1)
        let fill : X component → ∀ part, X part := fun input =>
          MeasurableEquiv.piCongrLeft X order.symm
            ((MeasurableEquiv.piFinSuccAbove (fun i : Fin 1 => X (order.symm i)) 0).symm
              (input, fun i : Fin 0 => Fin.elim0 i))
        have fillAt (input : X component) : fill input component = input := by
          dsimp only [fill, component]
          rw [MeasurableEquiv.piCongrLeft_apply_apply]
          exact congrArg Prod.fst
            ((MeasurableEquiv.piFinSuccAbove (fun i : Fin 1 => X (order.symm i)) 0).apply_symm_apply
              (input, fun i : Fin 0 => Fin.elim0 i))
        let iso := soleComponentIso data wf small noEmpty component
        let target := componentRestrictionData data wf {component}
        let targetWf := (canonicalComponentRestrictionRealization wf {component}).targetWellFormed
        let targetFixed := fixedPhaseEquiv iso d fixed
        let targetTop := soleComponent_fixedEndsAreTop data wf small noEmpty component fixedAreTop
        have recovery (input : X component) :
            (iso.definition73RealStateMeasurableEquiv d).symm
              ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)).symm
                (input, fixedTopToAllFixed target targetTop targetFixed)) = restore (fill input) := by
          have same := sole_component_recovery data wf small noEmpty fixedAreTop component d
            fixed (fill input)
          rw [fillAt] at same
          exact same
        calc
          _ = ∫⁻ state, Q ((iso.definition73RealStateMeasurableEquiv d).symm state)
              ∂retainedFixedTopKernel targetWf.parentAcyclic.definition73AtomLinearization
                targetWf.linePathWellFormed (componentPresentations data wf presentations component)
                epsilon targetFixed :=
            lintegral_retained_eq_sole_component data wf small noEmpty component
              sourceSchedule
              targetWf.parentAcyclic.definition73AtomLinearization presentations epsilon fixed hQ
          _ = ∫⁻ input, Q ((iso.definition73RealStateMeasurableEquiv d).symm
              ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)).symm
                (input, fixedTopToAllFixed target targetTop targetFixed))) ∂laws component :=
            lintegral_retainedFixedTopKernel_starInverse target targetWf.linePathWellFormed
              targetWf.parentAcyclic.definition73AtomLinearization targetTop
              (componentPresentations data wf presentations component) epsilon targetFixed
              (hQ.comp (iso.definition73RealStateMeasurableEquiv d).symm.measurable)
          _ = ∫⁻ input, Q (restore (fill input)) ∂laws component := by
            apply lintegral_congr
            intro input
            exact congrArg Q (recovery input)
          _ = orderedLIntegral order laws (fun values => Q (restore values)) := rfl
  apply anyOrder
  change Fintype.card data.incidence.MoleculeComponent ≤ 1
  letI := subsingleton_components_of_small_noEmpty data wf small noEmpty
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

end

end Boltzmann.Molecule.SmallComponentOrderedLeaf
