module

public import Boltzmann.Molecule.Definition73PrintedHistoryResidual
public import Boltzmann.Molecule.Definition73RegularContactSupport
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable embedding of the actual strict printed-history coordinates

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and the local coordinate integrations in Proposition 7.5, printed pages
64--67. The existing global residual map reads each incoming phase pair
from the reconstructed shared-edge state and retains all actual bottom
phases. Its proved triangular injectivity on the all-atom strict incoming
stratum gives a measurable embedding of precisely that restriction.

The standard-Borel and countable-separation properties are supplied by the
actual finite products of Euclidean phase and real-time coordinates. The
measurable strict subtype inherits its standard-Borel structure; no such
structure or injectivity is added as a hypothesis. Measurable subsets of
the stratum have measurable images under the genuine coordinate map.

The zero-vector, prescribed-radius fiber on this stratum is exactly the
existing all-atom regular-contact conjunction on the decoded state. This
does not assert that the fiber is inhabited, physically realized, or of
positive measure. No Jacobian, measure transport, grazing nullity, product
of distributions, or global Delta identification is claimed. Every real
diameter, dimension, actual bottom end and empty-atom case is retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private instance printedHistory_standardBorel : StandardBorelSpace
    (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  letI : StandardBorelSpace (Definition73LocalPhaseTimeOutput d) := by infer_instance
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d M) := by
    change StandardBorelSpace (M.BottomEnd → PhasePoint d)
    infer_instance
  infer_instance

/-- The exact global strict-stratum restriction is a measurable embedding.
Its injectivity is derived from the actual schedule, and the standard-Borel
subtype instance is derived from the already proved measurable stratum. -/
theorem measurableEmbedding_definition73PrintedHistoryResidual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    MeasurableEmbedding
      ((definition73PrintedHistoryStrictStratum (d := d) hpath presentations).restrict
        (definition73PrintedHistoryResidual hpath presentations epsilon)) := by
  letI : StandardBorelSpace
      (definition73PrintedHistoryStrictStratum (d := d) hpath presentations) :=
    (measurableSet_definition73PrintedHistoryStrictStratum hpath presentations).standardBorel
  exact ((measurable_definition73PrintedHistoryResidual hpath presentations epsilon).comp
    measurable_subtype_coe).measurableEmbedding
      (Set.injOn_iff_injective.mp
        (injOn_definition73PrintedHistoryResidual schedule hpath presentations epsilon))

/-- Every measurable subset of the exact strict stratum has measurable
image, without choosing a totalized inverse or assuming image regularity. -/
theorem measurableSet_image_definition73PrintedHistoryResidual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (event : Set (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)))
    (hevent : MeasurableSet event)
    (hstratum : event ⊆ definition73PrintedHistoryStrictStratum hpath presentations) :
    MeasurableSet (definition73PrintedHistoryResidual hpath presentations epsilon '' event) :=
  hevent.image_of_measurable_injOn
    (measurable_definition73PrintedHistoryResidual hpath presentations epsilon)
    ((injOn_definition73PrintedHistoryResidual schedule hpath presentations epsilon).mono hstratum)

/-- On the actual strict stratum, zero printed vector residuals and the
prescribed radius are exactly the existing regular-contact equations at
every original atom of the inverse-chart shared state. No existence follows. -/
theorem definition73PrintedHistoryResidual_eq_zero_radius_iff_regularContact
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    (history ∈ definition73PrintedHistoryStrictStratum hpath presentations ∧
      definition73PrintedHistoryResidual hpath presentations epsilon history =
        (history.1, fun _ : M.Atom ↦ (0, epsilon))) ↔
      ∀ atom : M.Atom,
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history ∈
          (presentations atom).definition73RegularContactStateSet epsilon := by
  let state := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history
  have hcoordinates (atom : M.Atom) :
      (presentations atom).kernelOutputCoordinates state = history.2 atom :=
    congrFun (congrArg Prod.snd
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).apply_symm_apply
        history)) atom
  have hlocal (atom : M.Atom) :
      ((history.2 atom).2 ∈ definition73IncomingTimes
          (((presentations atom).incomingPhasePair state.1).1.1 -
            ((presentations atom).incomingPhasePair state.1).2.1)
          (((presentations atom).incomingPhasePair state.1).1.2 -
            ((presentations atom).incomingPhasePair state.1).2.2) ∧
        (definition73PrintedHistoryResidual hpath presentations epsilon history).2 atom =
          (0, epsilon)) ↔
        state ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    change (_ ∧ definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
        ((presentations atom).incomingPhasePair state.1) (history.2 atom) = (0, epsilon)) ↔ _
    rw [definition73PrintedPhaseRadiusCoordinates_eq_zero_radius_iff]
    have hphase : (presentations atom).outgoingPhasePair state.1 = (history.2 atom).1 :=
      congrArg Prod.fst (hcoordinates atom)
    have htime := congrArg Prod.snd (hcoordinates atom)
    change state.2 atom = (history.2 atom).2 at htime
    change (_ ∧ (_ ∧ _)) ↔
      (state.2 atom ∈ definition73IncomingTimes
          (((presentations atom).incomingPhasePair state.1).1.1 -
            ((presentations atom).incomingPhasePair state.1).2.1)
          (((presentations atom).incomingPhasePair state.1).1.2 -
            ((presentations atom).incomingPhasePair state.1).2.2) ∧
        ‖((presentations atom).incomingPhasePair state.1).1.1 -
            ((presentations atom).incomingPhasePair state.1).2.1 + state.2 atom •
              (((presentations atom).incomingPhasePair state.1).1.2 -
                ((presentations atom).incomingPhasePair state.1).2.2)‖ = epsilon ∧
        (presentations atom).outgoingPhasePair state.1 =
          definition73SerialOutput (M.atomKind atom) epsilon
            (state.2 atom, (presentations atom).incomingPhasePair state.1))
    rw [htime, hphase]
    exact and_congr_right fun _ ↦ and_comm
  constructor
  · rintro ⟨hstrict, hresidual⟩ atom
    exact (hlocal atom).mp
      ⟨hstrict atom, congrFun (congrArg Prod.snd hresidual) atom⟩
  · intro hregular
    have hall := fun atom : M.Atom ↦ (hlocal atom).mpr (hregular atom)
    refine ⟨fun atom ↦ (hall atom).1, ?_⟩
    apply Prod.ext
    · rfl
    · funext atom
      exact (hall atom).2

end

end Boltzmann.Molecule
