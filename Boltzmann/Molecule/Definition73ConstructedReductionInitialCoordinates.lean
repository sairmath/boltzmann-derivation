module

public import Boltzmann.Molecule.Definition73AssembledGeneralReductionRoundTrip
public import Boltzmann.Molecule.AssociatedReductionNormalizedInitialCoordinates

/-!
# Initial coordinates of the actual constructed general reduction

Locked source: arXiv:2408.07818v3, Definitions 3.3 and 3.7--3.8,
Definition 7.3 and Remark 7.4(1), printed pages 26--28 and 64--67.
The reduction constructed from complete original regular C/O data induces
exactly the normalized labeling supplied to its actual assembly. This is
proved from its genuine segment-piece particle reader at each original
bottom edge, not from distinct initial phase values or a label-alignment
assumption.

Its initial configuration is consequently the EXISTING normalized bottom
chart of the original bottom tuple after the inverse bottom-clock map.
That inverse transports phases by PLUS the fixed local origin; the forward
bottom-clock map still uses MINUS that origin. All original constructor
hypotheses, the whole real time domain and explicit time injectivity are
retained, as are all original lines and empty ends. These are pointwise
identities, not prescribed-flow, physical-indicator or positive-mass claims,
and do not alter the separate printed sign in equation (7.8).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}
variable (hWF : data.WellFormed) (hd : 2 ≤ d)
variable (hlowest : 1 ≤ data.layers.bounds.ellLo)
variable (labels : NormalizedLineLabeling data.incidence)
variable (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
variable (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
variable (hinjective : Function.Injective state.2)

/-- The actual constructed reduction induces the supplied original line
labeling, through its proved particle reader on genuine segment members. -/
theorem definition73AssembledGeneralAssociatedReduction_lineParticleEquiv :
    (hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels presentations tau
      hepsilon state hregular hD hinjective).lineParticleEquiv = labels := by
  let reduction := hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
    presentations tau hepsilon state hregular hD hinjective
  apply Equiv.ext
  intro line
  change reduction.lineParticle line = labels line
  let edge := (hWF.lineEndWellFormed.bottomEndOf line).1
  have originalOwner : data.incidence.lineOfEdge edge = line :=
    hWF.lineEndWellFormed.lineOfEdge_bottomEndOf line
  have actual :
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle =
        labels (data.incidence.lineOfEdge edge) :=
    (hWF.definition73AssembledGeneralAssociatedReduction_segmentPieceEquiv_spec
      hd hlowest labels presentations tau hepsilon state hregular hD hinjective
      (data.incidence.maximalOvSegmentOf edge) edge
      (data.incidence.mem_maximalOvSegmentOf edge)).1
  have owner := reduction.segmentPiece_particle_eq_lineParticle edge
  rw [originalOwner] at actual owner
  exact owner.symm.trans actual

include hd hlowest presentations hepsilon hregular hD hinjective

/-- The actual inverse-clock assembly starts at the existing normalized
chart of the inverse-clock original bottom tuple, with no relabeling left. -/
theorem definition73AssembledGeneralAssociatedReduction_initialConfiguration :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
    (hWF.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2) 0 =
      definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        hWF.lineEndWellFormed labels d
        ((definition73BottomClockOriginMeasurableEquiv origin).symm
          (definition73BottomEndPhaseRestriction state.1)) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  let gamma : RawTrajectory d data.incidence.lineCount :=
    hWF.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2
  let reduction := hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
    presentations tau hepsilon state hregular hD hinjective
  have actualLabels : reduction.lineParticleEquiv = labels :=
    hWF.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv hd hlowest labels
      presentations tau hepsilon state hregular hD hinjective
  have absolute : reduction.absoluteClockEdgePhase = state.1 :=
    hWF.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase hd hlowest
      labels presentations tau hepsilon state hregular hD hinjective
  have boundary := reduction.absoluteBottom_eq_clocked_inverse_normalizedInitial labels
  rw [actualLabels, absolute] at boundary
  have relabeled :
      (fun particle ↦ gamma 0 ((labels.symm.trans labels) particle)) = gamma 0 := by
    funext particle
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [relabeled] at boundary
  change definition73BottomEndPhaseRestriction state.1 =
    definition73BottomClockOriginMeasurableEquiv origin
      ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        hWF.lineEndWellFormed labels d).symm (gamma 0)) at boundary
  change gamma 0 =
    definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      hWF.lineEndWellFormed labels d
      ((definition73BottomClockOriginMeasurableEquiv origin).symm
        (definition73BottomEndPhaseRestriction state.1))
  apply (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    hWF.lineEndWellFormed labels d).symm.injective
  rw [MeasurableEquiv.symm_apply_apply]
  apply (definition73BottomClockOriginMeasurableEquiv
    (d := d) (M := data.incidence) origin).injective
  rw [MeasurableEquiv.apply_symm_apply]
  exact boundary.symm

end

end Boltzmann.Molecule.MoleculeData.WellFormed
