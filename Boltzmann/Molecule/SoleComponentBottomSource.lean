module

public import Boltzmann.Molecule.SmallSoleComponentIso
public import Boltzmann.Molecule.Definition818ActualComponentProfileDensity
public import Boltzmann.Molecule.RetainedBottomIsoSource
public import Boltzmann.Molecule.RetainedBottomStarFiber

/-!
# The genuine retained-bottom source of the actual sole component

For a well-formed molecule with at most one atom and no empty edges, a
supplied complete component is the whole incidence through the existing
literal sole-component isomorphism. The independent retained-bottom law
therefore maps to that component's OWN retained-bottom law at every supplied
fixed-bottom tuple, with its actual inherited presentation family.

When all original fixed ends are bottom, the component has the same property
and the transported fixed-bottom tuple expands to exactly the existing
all-fixed restriction of the SAME original input. No source, alignment,
all-C, fullness, positivity, finiteness, or ambient-AE premise is introduced.
This is a sole-component source and boundary result, not a tree executor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SoleComponentBottomSource

open Classical MeasureTheory ComponentRestrictionConstruction
open SmallSoleComponentIso ActualComponentProfileDensity ActualComponentCarrierPartition
open RetainedFixedBottomDisintegration RetainedBottomIsoSource RetainedBottomStarFiber
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (small : data.incidence.atomCount ≤ 1)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (component : data.incidence.MoleculeComponent)

local notation "Part" => MoleculeData.incidence (componentRestrictionData data wf
  (Singleton.singleton component : Finset data.incidence.MoleculeComponent))
local notation "R" => canonicalComponentRestrictionRealization wf
  (Singleton.singleton component : Finset data.incidence.MoleculeComponent)
local notation "iso" => soleComponentIso data wf small noEmpty component

/-- The literal all-edge/time restriction sends the original independent
retained-bottom fiber to the actual component's own retained-bottom fiber.
Both schedules are arbitrary; the target family is the actual inherited one. -/
theorem map_retained_sole_component
    (sourceSchedule : data.incidence.Definition73AtomLinearization)
    (targetSchedule : (Part).Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedBottomPhase d data.incidence) :
    (retainedFixedBottomKernel sourceSchedule presentations epsilon fixed).map
        (R).pullbackAllEdgeRealAssociatedState =
      retainedFixedBottomKernel targetSchedule
        (componentPresentations data wf presentations component) epsilon
        (fixedPhaseEquiv (iso) d fixed) := by
  have maps : (fun state => (iso).definition73RealStateMeasurableEquiv d state) =
      (R).pullbackAllEdgeRealAssociatedState (d := d) := by
    funext state
    exact soleComponentIso_rawState data wf small noEmpty component state
  rw [← maps]
  exact map_retainedFixedBottomKernel_iso (iso) wf.linePathWellFormed
    sourceSchedule targetSchedule presentations
    (componentPresentations data wf presentations component) epsilon fixed

/-- The SAME measurable complete raw test is recovered by the inverse of
the actual incidence decoder. Signed clocks and all fixed coordinates stay
inside the test; neither zero nor infinite mass is normalized. -/
theorem lintegral_retained_eq_sole_component
    (sourceSchedule : data.incidence.Definition73AtomLinearization)
    (targetSchedule : (Part).Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedBottomPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedBottomKernel sourceSchedule presentations epsilon fixed) =
      ∫⁻ state, Q (((iso).definition73RealStateMeasurableEquiv d).symm state)
        ∂retainedFixedBottomKernel targetSchedule
          (componentPresentations data wf presentations component) epsilon
          (fixedPhaseEquiv (iso) d fixed) := by
  have identity := lintegral_retainedFixedBottomKernel_iso (iso)
    wf.linePathWellFormed sourceSchedule targetSchedule presentations
    (componentPresentations data wf presentations component) epsilon fixed
    (hQ.comp ((iso).definition73RealStateMeasurableEquiv d).symm.measurable)
  simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using identity

include small noEmpty in
/-- Every actual component fixed edge is bottom, derived from the SAME
original fixed edge through the proved sole-component incidence isomorphism. -/
theorem soleComponent_fixedEndsAreBottom
    (fixedAreBottom : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsBottomEnd edge)
    (edge : (componentRestrictionData data wf {component}).incidence.Edge)
    (fixed : edge ∈ (componentRestrictionData data wf {component}).incidence.fixedEndEdges) :
    (componentRestrictionData data wf {component}).incidence.IsBottomEnd edge := by
  let e := soleComponentIso data wf small noEmpty component
  have originalFixed : e.symm.edgeEquiv edge ∈ data.incidence.fixedEndEdges :=
    (FixedTopIsoVolume.fixed_mem_map e.symm edge).mpr fixed
  exact (e.symm.isBottomEnd_iff edge).mp
    (fixedAreBottom (e.symm.edgeEquiv edge) originalFixed)

/-- The component receives exactly its existing all-fixed restriction of
the supplied original bottom-only tuple, through the literal edge decoder. -/
theorem soleComponent_allFixedBoundary
    (fixedAreBottom : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsBottomEnd edge)
    (d : ℕ) (fixed : FixedBottomPhase d data.incidence) :
    fixedBottomToAllFixed (componentRestrictionData data wf {component})
        (soleComponent_fixedEndsAreBottom data wf small noEmpty component fixedAreBottom)
        (fixedPhaseEquiv (iso) d fixed) =
      fixedRestriction data wf d
        (fixedBottomToAllFixed data fixedAreBottom fixed) component := by
  funext edge
  let e := soleComponentIso data wf small noEmpty component
  let targetBottom : FixedBottomEdge (componentRestrictionData data wf {component}).incidence :=
    fixedEdgeAsBottom (componentRestrictionData data wf {component})
      (soleComponent_fixedEndsAreBottom data wf small noEmpty component fixedAreBottom) edge
  let originalBottom : FixedBottomEdge data.incidence := (fixedEdgeEquiv e).symm targetBottom
  change fixedPhaseEquiv e d fixed targetBottom =
    fixed (fixedEdgeAsBottom data fixedAreBottom (fixedEdgeOriginal data wf component edge))
  have transport :
      fixedPhaseEquiv e d fixed ((fixedEdgeEquiv e) originalBottom) = fixed originalBottom := by
    simp only [fixedPhaseEquiv, MeasurableEquiv.piCongrLeft_apply_apply]
  have atTarget : fixedPhaseEquiv e d fixed targetBottom = fixed originalBottom := by
    simpa only [originalBottom, Equiv.apply_symm_apply] using transport
  have same : originalBottom =
      fixedEdgeAsBottom data fixedAreBottom (fixedEdgeOriginal data wf component edge) := by
    apply Subtype.ext
    apply Subtype.ext
    change e.edgeEquiv.symm edge.val = edgeSigmaEquiv data wf ⟨component, edge.val⟩
    exact (soleComponentIso_edge data wf small noEmpty component edge.val).trans
      (edgeSigmaEquiv_apply data wf component edge.val).symm
  exact atTarget.trans (congrArg fixed same)

end

end Boltzmann.Molecule.SoleComponentBottomSource
