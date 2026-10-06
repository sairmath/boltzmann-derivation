module

public import Boltzmann.HardSphere.Definition514AssociatedForwardAssembly
public import Boltzmann.HardSphere.Definition514AssociatedForwardEvents
public import Boltzmann.HardSphere.Definition514AssociatedStructuralGluing

/-!
# Structural laws for forward associated component restriction

Parent order, same-line particle ownership, and shifted physical layer windows
restrict directly from an ambient labeled associated reduction to each exact
Definition-5.14 component.  These laws use the common ambient event time and
the carrier-exact segment restriction; collision and overlap side incidence
remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (ambientReduction : LabeledAssociatedTopologicalReduction M.1.data
      epsilon trajectory layerWidth.1 ambientLabels)

/-- Local parent edges inherit strict ambient event-time order through the
literal component atom embedding. -/
theorem definition514AssociatedForwardEventTime_parent_order
    (part : Option (Definition514SingleRoot M Hprev))
    {parent child :
      (definition514ComponentPart M Hprev part).data.incidence.Atom}
    (hparent : (definition514ComponentPart M Hprev part).data.incidence.Parent
      parent child) :
    definition514AssociatedForwardEventTime M Hprev layerWidth ambientLabels
        trajectory ambientReduction part child <
      definition514AssociatedForwardEventTime M Hprev layerWidth ambientLabels
        trajectory ambientReduction part parent := by
  exact ambientReduction.reduction.parent_time_order
    (definition514ActualComponentRestriction_parent_source M Hprev part hparent)

/-- Local same-line maximal segments carry the same projected particle. -/
theorem definition514AssociatedForward_sameLine_sameParticle
    (part : Option (Definition514SingleRoot M Hprev))
    (first second :
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (hsame : first.BelongToSameLine second) :
    (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory ambientReduction part
        first).1.particle =
      (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
        layerWidth ambientLabels componentLabels trajectory ambientReduction
          part second).1.particle := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  have hsource := definition514ActualComponentRestriction_segments_sameLine_source
    M Hprev part first second hsame
  have hambient := ambientReduction.reduction.sameLine_sameParticle
    (restriction.cSkeletonEdgeEquivSelectedSource first).1
    (restriction.cSkeletonEdgeEquivSelectedSource second).1 hsource
  apply (definition514ComponentIndexEmbedding M Hprev ambientLabels part
    (componentLabels part)).injective
  rw [definition514RestrictLabeledAssociatedSegmentPieceEquiv_particle,
    definition514RestrictLabeledAssociatedSegmentPieceEquiv_particle]
  exact hambient

/-- The common embedded-source event time lies in the exact local shifted
physical layer window. -/
theorem definition514AssociatedForwardEventTime_layer
    (part : Option (Definition514SingleRoot M Hprev))
    (atom : (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    definition514AssociatedForwardEventTime M Hprev layerWidth ambientLabels
        trajectory ambientReduction part atom ∈
      associatedLayerTimeWindow
        (definition514ComponentPart M Hprev part).data layerWidth.1
        ((definition514ComponentPart M Hprev part).data.layers.atomLayer atom) := by
  have hsource := ambientReduction.reduction.layer_time
    (definition514ComponentAtomEmbedding M Hprev part atom)
  have hwindow := definition514ComponentAssociatedLayerTimeWindow_eq M Hprev
    layerWidth.1 ⟨part, atom⟩
  change ambientReduction.reduction.events.eventTime
      (definition514ComponentAtomEmbedding M Hprev part atom) ∈ _
  rw [← hwindow]
  simpa only [definition514ComponentAtomFamilyEquiv_apply] using hsource

end

end Boltzmann.HardSphere
