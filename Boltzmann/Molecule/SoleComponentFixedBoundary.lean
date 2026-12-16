module

public import Boltzmann.Molecule.SmallSoleComponentIso
public import Boltzmann.Molecule.FixedTopIsoVolume
public import Boltzmann.Molecule.Definition818ActualComponentProfileDensity
public import Boltzmann.Molecule.Definition73RetainedTopStarFiber

/-!
# The literal supplied fixed boundary of the actual sole component

The proved original-to-component incidence isomorphism transports top-only
fixed ends to the actual singleton component. Its fixed-top phase transport
then gives exactly the existing complete-component all-fixed restriction.
The equality uses the literal inverse edge decoder, not an alignment premise.

This is finite boundary geometry. The existing RetainedTopStarFiber theorems
already supply each retained law's raw/star inverse at every fixed tuple;
no source, kernel, normalization or almost-everywhere transfer is added here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SoleComponentFixedBoundary

open Classical ComponentRestrictionConstruction
open SmallSoleComponentIso FixedTopIsoVolume RetainedFixedTopDisintegration
open TerminalCutTopCoordinates ActualComponentCarrierPartition ActualComponentProfileDensity

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (small : data.incidence.atomCount ≤ 1)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (component : data.incidence.MoleculeComponent)

include small noEmpty in
/-- Every actual component fixed edge is top, derived from the SAME
original edge through the proved sole-component incidence isomorphism. -/
theorem soleComponent_fixedEndsAreTop
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (edge : (componentRestrictionData data wf {component}).incidence.Edge)
    (fixed : edge ∈ (componentRestrictionData data wf {component}).incidence.fixedEndEdges) :
    (componentRestrictionData data wf {component}).incidence.IsTopEnd edge := by
  let iso := soleComponentIso data wf small noEmpty component
  have originalFixed : iso.symm.edgeEquiv edge ∈ data.incidence.fixedEndEdges :=
    (fixed_mem_map iso.symm edge).mpr fixed
  exact (iso.symm.isTopEnd_iff edge).mp
    (fixedAreTop (iso.symm.edgeEquiv edge) originalFixed)

/-- The actual terminal component receives exactly its existing all-fixed
restriction of the supplied original tuple. No all-C or fullness is used. -/
theorem soleComponent_allFixedBoundary
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (d : ℕ) (fixed : FixedTopPhase d data.incidence) :
    fixedTopToAllFixed (componentRestrictionData data wf {component})
        (soleComponent_fixedEndsAreTop data wf small noEmpty component fixedAreTop)
        (fixedPhaseEquiv (soleComponentIso data wf small noEmpty component) d fixed) =
      fixedRestriction data wf d (fixedTopToAllFixed data fixedAreTop fixed) component := by
  funext edge
  let iso := soleComponentIso data wf small noEmpty component
  let targetTop : FixedTopEdge (componentRestrictionData data wf {component}).incidence :=
    fixedEdgeAsTop (componentRestrictionData data wf {component})
      (soleComponent_fixedEndsAreTop data wf small noEmpty component fixedAreTop) edge
  let originalTop : FixedTopEdge data.incidence := (fixedEdgeEquiv iso).symm targetTop
  change fixedPhaseEquiv iso d fixed targetTop =
    fixed (fixedEdgeAsTop data fixedAreTop (fixedEdgeOriginal data wf component edge))
  have transport :
      fixedPhaseEquiv iso d fixed ((fixedEdgeEquiv iso) originalTop) = fixed originalTop := by
    simp only [fixedPhaseEquiv, MeasurableEquiv.piCongrLeft_apply_apply]
  have atTarget : fixedPhaseEquiv iso d fixed targetTop = fixed originalTop := by
    simpa only [originalTop, Equiv.apply_symm_apply] using transport
  have same : originalTop =
      fixedEdgeAsTop data fixedAreTop (fixedEdgeOriginal data wf component edge) := by
    apply Subtype.ext
    apply Subtype.ext
    change iso.edgeEquiv.symm edge.val = edgeSigmaEquiv data wf ⟨component, edge.val⟩
    exact (soleComponentIso_edge data wf small noEmpty component edge.val).trans
      (edgeSigmaEquiv_apply data wf component edge.val).symm
  exact atTarget.trans (congrArg fixed same)

end

end Boltzmann.Molecule.SoleComponentFixedBoundary
