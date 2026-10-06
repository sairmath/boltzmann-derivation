module

public import Boltzmann.HardSphere.AlexanderPrescribedOrderedEvents
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixParentOrder
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixLineCarriers

/-!
# Actual incoming events on the constructed prefix incidence

The jointly proved chronological equivalence is transported through the
fixed literal atom naming. A single selected map supplies every theorem
below: real collision witnesses, exact observation bounds, injectivity,
actual particle-line incidences and strict parent-time order.

No target trajectory-realization field is assumed. This is the event part
of the incoming construction, NOT yet a closed-terminal topological
reduction or a maximal-trajectory-piece correspondence. In particular an
event at the observation is excluded and an actual earlier event at zero
is included. Physical dimension and diameter are the unchanged parameters
of the actual collision word; this structural transport requires no new
dimension or positivity premise beyond those actual witnesses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {γ : RawTrajectory d data.incidence.lineCount} {T : ℝ≥0}
  {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}

/-- The fixed actual target atom carrier is genuinely equivalent to the
strict incoming collision-time carrier, via the jointly proved event map. -/
def eventEquiv (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (acyclic : data.incidence.ParentAcyclic) :
    (incidence data completed).Atom ≃ {t : ℝ≥0 // CollisionAt ε γ t ∧ t < T} :=
  (atomNaming data completed).symm.trans
    (parsed.exists_orderedEventEquiv actual acyclic).choose

/-- The real physical collision time assigned to an actual named atom. -/
def eventTime (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (acyclic : data.incidence.ParentAcyclic) (atom : (incidence data completed).Atom) : ℝ≥0 :=
  (eventEquiv actual parsed acyclic atom).1

/-- Every named event is strictly before the incoming observation. -/
theorem eventTime_lt (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (acyclic : data.incidence.ParentAcyclic) (atom : (incidence data completed).Atom) :
    eventTime actual parsed acyclic atom < T :=
  (eventEquiv actual parsed acyclic atom).2.2

/-- The assigned time is an actual physical collision, not a formal tag. -/
theorem eventTime_collision (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (acyclic : data.incidence.ParentAcyclic) (atom : (incidence data completed).Atom) :
    CollisionAt ε γ (eventTime actual parsed acyclic atom) :=
  (eventEquiv actual parsed acyclic atom).2.1

/-- Distinct literal atoms cannot be assigned the same physical event time. -/
theorem eventTime_injective (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (acyclic : data.incidence.ParentAcyclic) :
    Function.Injective (eventTime actual parsed acyclic) := by
  intro first second equal
  exact (eventEquiv actual parsed acyclic).injective (Subtype.ext equal)

/-- Actual target parent bonds strictly increase physical event time.
Source acyclicity is explicit; no target time-order certificate is used. -/
theorem eventTime_parent_order (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (acyclic : data.incidence.ParentAcyclic)
    {parent child : (incidence data completed).Atom}
    (step : (incidence data completed).Parent parent child) :
    eventTime actual parsed acyclic child < eventTime actual parsed acyclic parent :=
  (parsed.exists_orderedEventEquiv actual acyclic).choose_spec.2 _ _ (parent_reflects step)

/-- The SAME chronological event map preserves the actual unordered
particle pair and its two target line incidences, with an oriented normal
and the full physical collision law at precisely that mapped time. -/
theorem eventTime_physical_pair (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (acyclic : data.incidence.ParentAcyclic) (atom : (incidence data completed).Atom) :
    ∃ (pair : AlexanderBackwardPair data.incidence.lineCount)
        (normal : Boltzmann.Velocity d) (first second : data.incidence.Line),
      Sym2.mk pair.1.1 pair.1.2 = Sym2.mk (labels first) (labels second) ∧
      (incidence data completed).AtomOnLine atom first ∧
      (incidence data completed).AtomOnLine atom second ∧
      CollisionAtPair ε γ (eventTime actual parsed acyclic atom) pair.1.1 pair.1.2 normal := by
  obtain ⟨retained, rfl⟩ := (atomNaming data completed).surjective atom
  obtain ⟨pair, normal, ⟨first, second, endpoints, onLines⟩, physical⟩ :=
    (parsed.exists_orderedEventEquiv actual acyclic).choose_spec.1 retained
  refine ⟨pair, normal, first, second, endpoints,
    (atomOnLine_naming_iff retained first).mpr onLines.1,
    (atomOnLine_naming_iff retained second).mpr onLines.2, ?_⟩
  simpa only [eventTime, eventEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] using physical

end Boltzmann.Molecule.AlexanderPrescribedPrefix
