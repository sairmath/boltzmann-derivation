module

public import Boltzmann.Molecule.ActualCutTreeRegularContact
public import Boltzmann.Molecule.Definition818ActualTerminalFixedOrigin

/-!
# One original coordinate for every actual terminal all-edge reader


Choose the literal original edge once, before dimension, original fixed
values or integrated inputs. A terminal star uses the existing original
star equivalence. A terminal fixed end uses the already proved supplied
original-fixed or earlier-terminal-star provenance; the latter then uses
that same original star equivalence. This is not an injective map of all
edges: distinct fixed copies can read one original coordinate.

The resulting full-phase equality holds on every input, without contact,
affected-bond diagonal, positivity or a measure premise. In particular the
original fixed variables have not been fixed numerically in the algebraic
velocity space. Its terminal velocity reader is the literal linear
coordinate projection. Empty edges and all actual components are retained.

No selected compatible space, global free-route equality, contraction or
Proposition9.9 source-compatibility conclusion is introduced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalAllEdgeOrigin

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualTerminalStarOrigin ActualTerminalFixedOrigin ActualCutTreeRegularContact

noncomputable section

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (tree : CutTree data wellFormed)

private theorem exists_original_coordinate
    (terminal : TerminalComponent tree)
    (edge : (terminalData tree terminal).incidence.Edge) :
    ∃ original : data.incidence.Edge,
      ∀ (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (input : Definition73RealAssociatedVariables d data.incidence),
        (terminalState tree d originalFixed input terminal).1 edge =
          definition73GlueFixedPhase d data.incidence originalFixed input.1 original := by
  by_cases star : edge ∈ (terminalData tree terminal).incidence.starEdges
  · let targetStar : Definition73StarEdge (terminalData tree terminal).incidence := ⟨edge, star⟩
    refine ⟨(terminalStarSigmaEquiv tree ⟨terminal, targetStar⟩).val, ?_⟩
    intro d originalFixed input
    change definition73GlueFixedPhase d (terminalData tree terminal).incidence
      (terminalFixedParameters tree d originalFixed (terminalMeasurableEquiv tree d input) terminal)
      (terminalMeasurableEquiv tree d input terminal).1 targetStar.val = _
    rw [definition73GlueFixedPhase_apply_star, terminalMeasurableEquiv_phase,
      definition73GlueFixedPhase_apply_star]
  · let targetFixed : Definition73FixedEdge (terminalData tree terminal).incidence :=
      ⟨edge, ((terminalData tree terminal).incidence.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩
    rcases terminalFixedParameters_original_or_earlier tree terminal targetFixed with
      ⟨original, readback⟩ | ⟨earlier, _, originalStar, _, readback⟩
    · refine ⟨original.val, ?_⟩
      intro d originalFixed input
      change definition73GlueFixedPhase d (terminalData tree terminal).incidence
        (terminalFixedParameters tree d originalFixed (terminalMeasurableEquiv tree d input) terminal)
        (terminalMeasurableEquiv tree d input terminal).1 targetFixed.val = _
      rw [definition73GlueFixedPhase_apply_fixed, readback, definition73GlueFixedPhase_apply_fixed]
    · refine ⟨(terminalStarSigmaEquiv tree ⟨earlier, originalStar⟩).val, ?_⟩
      intro d originalFixed input
      change definition73GlueFixedPhase d (terminalData tree terminal).incidence
        (terminalFixedParameters tree d originalFixed (terminalMeasurableEquiv tree d input) terminal)
        (terminalMeasurableEquiv tree d input terminal).1 targetFixed.val = _
      rw [definition73GlueFixedPhase_apply_fixed, readback, terminalMeasurableEquiv_phase,
        definition73GlueFixedPhase_apply_star]

/-- One original all-edge label, chosen before any analytic variables.
No injectivity of this all-edge reader is asserted. -/
def terminalOriginalEdge (terminal : TerminalComponent tree)
    (edge : (terminalData tree terminal).incidence.Edge) : data.incidence.Edge :=
  Classical.choose (exists_original_coordinate tree terminal edge)

/-- Exact full-phase evaluation through the original star/fixed gluing,
at every dimension and every original fixed and integrated tuple. -/
theorem terminalState_phase_eq_original
    (terminal : TerminalComponent tree)
    (edge : (terminalData tree terminal).incidence.Edge)
    (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    (terminalState tree d originalFixed input terminal).1 edge =
      definition73GlueFixedPhase d data.incidence originalFixed input.1
        (terminalOriginalEdge tree terminal edge) :=
  Classical.choose_spec (exists_original_coordinate tree terminal edge) d originalFixed input

/-- The homogeneous velocity reading keeps original fixed velocities
among its variables, rather than selecting an affine fixed-value slice. -/
def terminalVelocityLinearMap (terminal : TerminalComponent tree)
    (edge : (terminalData tree terminal).incidence.Edge) (d : ℕ) :
    (data.incidence.Edge → Velocity d) →ₗ[ℝ] Velocity d :=
  LinearMap.proj (terminalOriginalEdge tree terminal edge)

/-- The linear map is the actual chosen original coordinate projection. -/
theorem terminalVelocityLinearMap_apply (terminal : TerminalComponent tree)
    (edge : (terminalData tree terminal).incidence.Edge) (d : ℕ)
    (velocity : data.incidence.Edge → Velocity d) :
    terminalVelocityLinearMap tree terminal edge d velocity =
      velocity (terminalOriginalEdge tree terminal edge) := rfl

/-- The linear coordinate map agrees with the SAME actual terminal
velocity, without a phase alignment or source-support hypothesis. -/
theorem terminalState_velocity_eq_linearMap (terminal : TerminalComponent tree)
    (edge : (terminalData tree terminal).incidence.Edge)
    (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    ((terminalState tree d originalFixed input terminal).1 edge).2 =
      terminalVelocityLinearMap tree terminal edge d
        (fun original => (definition73GlueFixedPhase d data.incidence originalFixed input.1 original).2) :=
  congrArg Prod.snd (terminalState_phase_eq_original tree terminal edge d originalFixed input)

end

end Boltzmann.Molecule.ActualTerminalAllEdgeOrigin
