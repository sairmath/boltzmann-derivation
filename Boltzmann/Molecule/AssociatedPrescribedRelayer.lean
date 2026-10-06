module

public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.Molecule.Governing

/-!
# Exact associated-to-prescribed relayer on the same incidence

Locked source: arXiv:2408.07818v3, Definitions 3.8 and 3.17 with
the complete Footnote 6, and Definition 3.22 / Remark 3.24, printed
pages 27--30 and 32--33.

A supplied genuine associated reduction already carries the complete
maximal-segment / global maximal-piece equivalence, actual collision
bijection, overlap embedding, both side-incidence laws, parent order,
particle ownership, admissibility and dimension restriction. This public
fieldwise construction retains those maps and the SAME physical trajectory.
It replaces only the molecule's layer and link data, with explicit actual
target well-formedness, first layer, positive width, terminal band and
every original event's membership in its prescribed layer window.

The exact horizon equality supplies the only dependent carrier transport.
The entire piece equivalence is read through its genuine horizon cast,
and the event clock is literally unchanged. No C-only restriction,
orientation convention, missing-event condition, new incidence alignment
or target reduction is assumed. Initial-link data are the explicitly
supplied target data; no source-to-target link equivalence is claimed.

This is a reusable constructor, not a proof of those target layer/window
conditions for a particular word. It does not select a history oracle,
repair the zero-layer first band, remove terminal events, or identify a
prescribed flow from its reduction certificate alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d N : ℕ} {source : MoleculeData} {epsilon : ℝ}
    {trajectory : RawTrajectory d N} {auxiliary : ℝ≥0}
    (reduction : AssociatedTopologicalReduction source epsilon trajectory auxiliary)
    (layers : LayerData source.incidence) (links : InitialLinkData source.incidence)
    (tau terminal : ℝ≥0) (firstLayer : layers.bounds.ellLo = 1)
    (widthPositive : 0 < tau)
    (horizon : associatedTransportTime source auxiliary = terminal)
    (wellFormed : (⟨source.incidence, layers, links⟩ : MoleculeData).WellFormed)
    (band : InPrescribedTerminalBand ⟨source.incidence, layers, links⟩ tau terminal)
    (layerTimes : ∀ atom : source.incidence.Atom,
      reduction.events.eventTime atom ∈
        prescribedLayerTimeWindow ⟨source.incidence, layers, links⟩ tau terminal
          (layers.atomLayer atom))

include reduction firstLayer widthPositive horizon wellFormed band layerTimes

/-- Retain every actual incidence, event and piece map while replacing
only the explicit target layers/links and their proved time obligations. -/
def toPrescribedWithLayers :
    PrescribedTopologicalReduction ⟨source.incidence, layers, links⟩
      epsilon trajectory tau terminal := by
  subst terminal
  exact
    { dimension_at_least_two := reduction.dimension_at_least_two
      firstLayer_eq_one := firstLayer
      epsilon_pos := reduction.epsilon_pos
      tau_pos := widthPositive
      terminal_in_band := band
      moleculeWellFormed := wellFormed
      trajectoryAdmissible := reduction.trajectoryAdmissible
      segmentPieceEquiv := reduction.segmentPieceEquiv
      events :=
        { eventTime := reduction.events.eventTime
          collisionEquiv := reduction.events.collisionEquiv
          overlapEmbedding := reduction.events.overlapEmbedding
          collision_time := reduction.events.collision_time
          overlap_time := reduction.events.overlap_time }
      collision_incidence := reduction.collision_incidence
      overlap_incidence := reduction.overlap_incidence
      parent_time_order := reduction.parent_time_order
      sameLine_sameParticle := reduction.sameLine_sameParticle
      layer_time := layerTimes }

/-- The relayer keeps the actual event clock at every original atom. -/
theorem toPrescribedWithLayers_eventTime (atom : source.incidence.Atom) :
    (reduction.toPrescribedWithLayers layers links tau terminal firstLayer widthPositive
      horizon wellFormed band layerTimes).events.eventTime atom =
        reduction.events.eventTime atom := by
  subst terminal
  rfl

/-- The WHOLE maximal-piece equivalence is the original one followed
only by the explicit equality cast of the common horizon. In particular
no piece, particle or global time-set representation is chosen anew. -/
theorem toPrescribedWithLayers_segmentPieceEquiv :
    (reduction.toPrescribedWithLayers layers links tau terminal firstLayer widthPositive
      horizon wellFormed band layerTimes).segmentPieceEquiv =
        reduction.segmentPieceEquiv.trans
          (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece trajectory) horizon)) := by
  subst terminal
  rfl

end

end Boltzmann.Molecule.AssociatedTopologicalReduction
