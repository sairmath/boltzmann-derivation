module

public import Boltzmann.Molecule.Section15RootPaddingTimeWord
public import Boltzmann.HardSphere.CanonicalCollisionWordMoleculeData

/-!
# Actual local-history clocks for the padded exceptional component

Source: (5.96), printed pages 59--60, and the original absolute domain
(7.5). The one-layer physical history runs on [0,tau]. Its actual query
may be the after-event midpoint selecting the first bad collision. All
events are strictly before that query and preserve their original times.

Positivity follows from the explicit POINTWISE noncollision at zero.
No almost-everywhere assertion is applied to an arbitrary trajectory.
No noncollision at the query is needed for the strict word's time-domain
claim; the separate after-event construction supplies it when required.
This proves clocks and lifespans, not the associated reduction indicator
or the earlier regular-layer/exceptional-terminal splice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.RegularTrajectoryOn
noncomputable section
open Classical Boltzmann.Molecule
open scoped NNReal

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query)

/-- Every actual strict-past event is in the strict LOCAL one-layer
window. Finite regularity alone does not exclude an event at zero. -/
theorem section15LocalStrictCollisionTime_window (tau : PositiveLayerWidth)
    (localBound : query ≤ tau.1) (noZero : ¬ CollisionAt epsilon gamma 0)
    (index : Fin regular.strictPastCollisionCount) :
    regular.strictPastCollisionTime index ∈ Set.Ioo 0 tau.1 := by
  have actual := regular.strictPastCollisionTime_spec index
  refine ⟨?_, actual.2.trans_le localBound⟩
  apply lt_of_le_of_ne (show (0 : ℝ≥0) ≤ regular.strictPastCollisionTime index from bot_le)
  intro equal
  exact noZero (equal ▸ actual.1)

variable (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryBound : query ≤ (ell : ℝ≥0) * tau.1)

local notation "word" => regular.strictPastCollisionOrderedPairs
local notation "times" => fun event : Fin (word).length => regular.strictPastCollisionTime
  (Fin.cast regular.strictPastCollisionOrderedPairs_length event)

theorem section15RootPaddingEventTime_bound
    (boundedQuery : query ≤ (ell : ℝ≥0) * tau.1) (event : Fin (word).length) :
    (times) event ≤ (ell : ℝ≥0) * tau.1 :=
  (regular.strictPastCollisionTime_spec
    (Fin.cast regular.strictPastCollisionOrderedPairs_length event)).2.le.trans boundedQuery

theorem section15RootPaddingEventTime_strictMono : StrictMono (times) := by
  intro first second less
  exact regular.strictMono_strictPastCollisionTime (show
    Fin.cast regular.strictPastCollisionOrderedPairs_length first <
      Fin.cast regular.strictPastCollisionOrderedPairs_length second from less)

local notation "bounds" => regular.section15RootPaddingEventTime_bound ell tau queryBound
local notation "ordered" => regular.section15RootPaddingEventTime_strictMono

/-- SAME canonical strict-word component and SAME physical particle,
with genuine empty root spectators and unchanged original labels. -/
def section15ActualRootPadding (particle : Fin N) (outputLayer s : ℕ) : LabeledMolecule :=
  section15WordComponentRootPadding (word) ell ellPositive tau (times) (bounds) (ordered)
    particle outputLayer s

/-- The actual original event clock pulled through the two exact atom
readers: complete-component restriction, then spectator padding. -/
def section15ActualRootPaddingLocalTime (particle : Fin N) (outputLayer s : ℕ) :
    (regular.section15ActualRootPadding ell ellPositive tau queryBound particle outputLayer s).data.incidence.Atom →
      ℝ≥0 :=
  section15WordComponentRootPaddingLocalTime (word) ell ellPositive tau (times) (bounds) (ordered)
    particle outputLayer s

theorem section15ActualRootPaddingLocalTime_window
    (localBound : query ≤ tau.1) (noZero : ¬ CollisionAt epsilon gamma 0)
    (particle : Fin N) (outputLayer s : ℕ)
    (atom : (regular.section15ActualRootPadding ell ellPositive tau queryBound
      particle outputLayer s).data.incidence.Atom) :
    regular.section15ActualRootPaddingLocalTime ell ellPositive tau queryBound
      particle outputLayer s atom ∈ Set.Ioo 0 tau.1 :=
  section15WordComponentRootPaddingLocalTime_window (word) ell ellPositive tau (times) (bounds)
    (ordered) particle outputLayer s
    (fun event => regular.section15LocalStrictCollisionTime_window tau localBound noZero
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event)) atom

theorem section15ActualRootPaddingLocalTime_associated_window
    (localBound : query ≤ tau.1) (noZero : ¬ CollisionAt epsilon gamma 0)
    (particle : Fin N) (outputLayer s : ℕ)
    (atom : (regular.section15ActualRootPadding ell ellPositive tau queryBound
      particle outputLayer s).data.incidence.Atom) :
    regular.section15ActualRootPaddingLocalTime ell ellPositive tau queryBound
      particle outputLayer s atom ∈
        associatedLayerTimeWindow
          (regular.section15ActualRootPadding ell ellPositive tau queryBound
            particle outputLayer s).data tau.1
          ((regular.section15ActualRootPadding ell ellPositive tau queryBound
            particle outputLayer s).data.layers.atomLayer atom) :=
  section15WordComponentRootPaddingLocalTime_associated_window (word) ell ellPositive tau (times)
    (bounds) (ordered) particle outputLayer s
    (fun event => regular.section15LocalStrictCollisionTime_window tau localBound noZero
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event)) atom

/-- Exact original absolute tuple for (7.5), with the required translation
written in the conclusion rather than hidden in a replacement clock. -/
theorem section15ActualRootPaddingAbsoluteTime_mem_domain
    (localBound : query ≤ tau.1) (noZero : ¬ CollisionAt epsilon gamma 0)
    (particle : Fin N) (outputLayer s : ℕ) :
    (fun atom => ((outputLayer : ℝ) - 1) * (tau.1 : ℝ) +
      (regular.section15ActualRootPaddingLocalTime ell ellPositive tau queryBound
        particle outputLayer s atom : ℝ)) ∈
      definition73RealAssociatedTimeDomain
        (regular.section15ActualRootPadding ell ellPositive tau queryBound
          particle outputLayer s).data.layers tau :=
  section15WordComponentRootPaddingAbsoluteTime_mem_domain (word) ell ellPositive tau (times)
    (bounds) (ordered) particle outputLayer s
    (fun event => regular.section15LocalStrictCollisionTime_window tau localBound noZero
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event))

/-- All particles have the actual single-layer lifespan; exactly [s]
continues to the root sentinel, including the added empty spectators. -/
theorem section15ActualRootPadding_lifespan
    (particle : Fin N) (outputLayer s : ℕ)
    (line : (regular.section15ActualRootPadding ell ellPositive tau queryBound
      particle outputLayer s).data.incidence.Line) :
    ((regular.section15ActualRootPadding ell ellPositive tau queryBound
      particle outputLayer s).data.layers.startLayer line).val = outputLayer ∧
      ((regular.section15ActualRootPadding ell ellPositive tau queryBound
        particle outputLayer s).data.layers.finishLayer line).endpointIndex =
          if (regular.section15ActualRootPadding ell ellPositive tau queryBound
            particle outputLayer s).labels line ∈ paperParticleLabelSet s
          then outputLayer + 1 else outputLayer :=
  ⟨section15RootPadding_startLayer _ _ _ _ line,
    section15RootPadding_finishIndex _ _ _ _ line⟩

end
end Boltzmann.HardSphere.RegularTrajectoryOn
