module

public import Boltzmann.Molecule.Definition73AtomBranchCoordinates
public import Boltzmann.Molecule.Definition73LebesgueTimeCarrier
public import Boltzmann.Molecule.Definition73LocalSwapCovariance

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: literal atom coordinates in the all-edge phase carrier

The local regular-contact kernel acts on an ordered pair of incoming phases
and returns an ordered pair of outgoing phases together with one real event
time.  This file attaches those six local coordinates to the actual raw
carriers of a molecule.  A branch presentation reads its incoming phases at
the `portEdge`s of its two displayed bottom ports and its outgoing phases at
the `portEdge`s of the corresponding two displayed top ports.

The all-edge carrier is essential here: without a fullness assumption, an
atom port can be incident to a fixed edge, which is not a coordinate of the
integrated `E_*` carrier.  The all-edge/real-time product below is therefore a
reader carrier, not a claim that every one of its coordinates is integrated
in equation (7.6).  The existing star/fixed measurable equivalence remains
the only bridge to the actual associated integration carrier.

Changing a presentation either leaves all coordinates fixed or exchanges
both branches simultaneously.  The final fiber statements use the proved
local kernel covariance under precisely that exchange.  They do not define
an insertion of an arbitrary outgoing pair into all edge phases: different
atom ports can refer to shared bond coordinates, so such an insertion needs a
separate global compatibility construction.

There is no fullness hypothesis, no product over atoms, no atomwise
independence assertion, no Cutting dependency, and no claim that this local
fiber is the full distribution `Delta_n` or equation (7.15).
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory

noncomputable section

/-! ## The exact all-edge/real-time reader carrier -/

/-- All literal edge phases together with one real time at every actual atom.

This carrier is used only to read the output coordinates of one atom.  It is
deliberately different from `Definition73RealAssociatedVariables`, whose
phase block is indexed only by the integrated star-edge carrier `E_*`. -/
abbrev Definition73AllEdgeRealAssociatedVariables (d : ℕ)
    (M : RawIncidence) :=
  Definition73AllEdgePhaseConfiguration d M × Definition73RealAtomTimes M

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-! ## Literal edge and phase pairs -/

/-- The ordered pair of actual incoming edges selected by the two displayed
bottom ports.  No particle-line renaming is performed. -/
def incomingEdgePair
    (presentation : M.Definition73AtomBranchPresentation atom) :
    M.Edge × M.Edge :=
  (M.portEdge presentation.bottomFirst,
    M.portEdge presentation.bottomSecond)

/-- The ordered pair of actual outgoing edges selected by the corresponding
two displayed top ports. -/
def outgoingEdgePair
    (presentation : M.Definition73AtomBranchPresentation atom) :
    M.Edge × M.Edge :=
  (M.portEdge presentation.topFirst,
    M.portEdge presentation.topSecond)

@[simp]
theorem incomingEdgePair_fst
    (presentation : M.Definition73AtomBranchPresentation atom) :
    presentation.incomingEdgePair.1 =
      M.portEdge presentation.bottomFirst :=
  rfl

@[simp]
theorem incomingEdgePair_snd
    (presentation : M.Definition73AtomBranchPresentation atom) :
    presentation.incomingEdgePair.2 =
      M.portEdge presentation.bottomSecond :=
  rfl

@[simp]
theorem outgoingEdgePair_fst
    (presentation : M.Definition73AtomBranchPresentation atom) :
    presentation.outgoingEdgePair.1 =
      M.portEdge presentation.topFirst :=
  rfl

@[simp]
theorem outgoingEdgePair_snd
    (presentation : M.Definition73AtomBranchPresentation atom) :
    presentation.outgoingEdgePair.2 =
      M.portEdge presentation.topSecond :=
  rfl

/-- Read the ordered incoming phase pair at the literal bottom-port edges. -/
def incomingPhasePair {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    PhasePoint d × PhasePoint d :=
  (zEdges (M.portEdge presentation.bottomFirst),
    zEdges (M.portEdge presentation.bottomSecond))

/-- Read the ordered outgoing phase pair at the literal top-port edges.  This
is only a projection from a complete all-edge phase tuple, not an insertion
or an assertion that the tuple satisfies the local collision relation. -/
def outgoingPhasePair {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    PhasePoint d × PhasePoint d :=
  (zEdges (M.portEdge presentation.topFirst),
    zEdges (M.portEdge presentation.topSecond))

@[simp]
theorem incomingPhasePair_fst {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    (presentation.incomingPhasePair zEdges).1 =
      zEdges (M.portEdge presentation.bottomFirst) :=
  rfl

@[simp]
theorem incomingPhasePair_snd {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    (presentation.incomingPhasePair zEdges).2 =
      zEdges (M.portEdge presentation.bottomSecond) :=
  rfl

@[simp]
theorem outgoingPhasePair_fst {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    (presentation.outgoingPhasePair zEdges).1 =
      zEdges (M.portEdge presentation.topFirst) :=
  rfl

@[simp]
theorem outgoingPhasePair_snd {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    (presentation.outgoingPhasePair zEdges).2 =
      zEdges (M.portEdge presentation.topSecond) :=
  rfl

/-- Incoming phase extraction is measurable on the complete all-edge phase
carrier. -/
theorem measurable_incomingPhasePair {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    Measurable (presentation.incomingPhasePair (d := d)) := by
  unfold incomingPhasePair
  fun_prop

/-- Outgoing phase extraction is measurable on the complete all-edge phase
carrier. -/
theorem measurable_outgoingPhasePair {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    Measurable (presentation.outgoingPhasePair (d := d)) := by
  unfold outgoingPhasePair
  fun_prop

/-! ## Readers for the existing local kernel carriers -/

/-- Read the input of the existing local regular-contact kernel from the
diameter and all literal edge phases. -/
def kernelInputCoordinates {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    ℝ × Definition73AllEdgePhaseConfiguration d M →
      ℝ × (PhasePoint d × PhasePoint d) :=
  fun source ↦ (source.1, presentation.incomingPhasePair source.2)

/-- Read the phase-before-time output coordinates of one atom from a complete
all-edge/real-time tuple.  This does not modify any edge or atom slot. -/
def kernelOutputCoordinates {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    Definition73AllEdgeRealAssociatedVariables d M →
      (PhasePoint d × PhasePoint d) × ℝ :=
  fun global ↦
    (presentation.outgoingPhasePair global.1, global.2 atom)

@[simp]
theorem kernelInputCoordinates_fst {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (source : ℝ × Definition73AllEdgePhaseConfiguration d M) :
    (presentation.kernelInputCoordinates source).1 = source.1 :=
  rfl

@[simp]
theorem kernelInputCoordinates_snd {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (source : ℝ × Definition73AllEdgePhaseConfiguration d M) :
    (presentation.kernelInputCoordinates source).2 =
      presentation.incomingPhasePair source.2 :=
  rfl

@[simp]
theorem kernelInputCoordinates_firstPhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (source : ℝ × Definition73AllEdgePhaseConfiguration d M) :
    (presentation.kernelInputCoordinates source).2.1 =
      source.2 (M.portEdge presentation.bottomFirst) :=
  rfl

@[simp]
theorem kernelInputCoordinates_secondPhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (source : ℝ × Definition73AllEdgePhaseConfiguration d M) :
    (presentation.kernelInputCoordinates source).2.2 =
      source.2 (M.portEdge presentation.bottomSecond) :=
  rfl

@[simp]
theorem kernelOutputCoordinates_fst {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (global : Definition73AllEdgeRealAssociatedVariables d M) :
    (presentation.kernelOutputCoordinates global).1 =
      presentation.outgoingPhasePair global.1 :=
  rfl

@[simp]
theorem kernelOutputCoordinates_snd {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (global : Definition73AllEdgeRealAssociatedVariables d M) :
    (presentation.kernelOutputCoordinates global).2 =
      global.2 atom :=
  rfl

@[simp]
theorem kernelOutputCoordinates_firstPhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (global : Definition73AllEdgeRealAssociatedVariables d M) :
    (presentation.kernelOutputCoordinates global).1.1 =
      global.1 (M.portEdge presentation.topFirst) :=
  rfl

@[simp]
theorem kernelOutputCoordinates_secondPhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (global : Definition73AllEdgeRealAssociatedVariables d M) :
    (presentation.kernelOutputCoordinates global).1.2 =
      global.1 (M.portEdge presentation.topSecond) :=
  rfl

/-- The actual atom-kernel input reader is jointly measurable in the diameter
and the complete all-edge phase tuple. -/
theorem measurable_kernelInputCoordinates {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    Measurable (presentation.kernelInputCoordinates (d := d)) := by
  unfold kernelInputCoordinates
  exact measurable_fst.prodMk
    ((measurable_incomingPhasePair presentation).comp measurable_snd)

/-- The actual phase-before-time atom-kernel output reader is measurable on
the all-edge/real-time carrier. -/
theorem measurable_kernelOutputCoordinates {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    Measurable (presentation.kernelOutputCoordinates (d := d)) := by
  unfold kernelOutputCoordinates
  exact ((measurable_outgoingPhasePair presentation).comp measurable_fst).prodMk
    ((measurable_pi_apply atom).comp measurable_snd)

/-! ## Direct and simultaneous-swap coordinate covariance -/

theorem incomingPhasePair_eq_of_direct {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (direct : Direct first second)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    first.incomingPhasePair zEdges = second.incomingPhasePair zEdges := by
  rcases direct with ⟨hBottomFirst, hBottomSecond, -, -⟩
  simp [incomingPhasePair, hBottomFirst, hBottomSecond]

theorem outgoingPhasePair_eq_of_direct {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (direct : Direct first second)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    first.outgoingPhasePair zEdges = second.outgoingPhasePair zEdges := by
  rcases direct with ⟨-, -, hTopFirst, hTopSecond⟩
  simp [outgoingPhasePair, hTopFirst, hTopSecond]

theorem incomingPhasePair_eq_swap_of_simultaneouslySwapped {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    first.incomingPhasePair zEdges =
      Prod.swap (second.incomingPhasePair zEdges) := by
  rcases swapped with ⟨hBottomFirst, hBottomSecond, -, -⟩
  simp [incomingPhasePair, Prod.swap, hBottomFirst, hBottomSecond]

theorem outgoingPhasePair_eq_swap_of_simultaneouslySwapped {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    first.outgoingPhasePair zEdges =
      Prod.swap (second.outgoingPhasePair zEdges) := by
  rcases swapped with ⟨-, -, hTopFirst, hTopSecond⟩
  simp [outgoingPhasePair, Prod.swap, hTopFirst, hTopSecond]

theorem kernelInputCoordinates_eq_of_direct {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (direct : Direct first second)
    (source : ℝ × Definition73AllEdgePhaseConfiguration d M) :
    first.kernelInputCoordinates source =
      second.kernelInputCoordinates source := by
  exact Prod.ext rfl (incomingPhasePair_eq_of_direct direct source.2)

theorem kernelOutputCoordinates_eq_of_direct {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (direct : Direct first second)
    (global : Definition73AllEdgeRealAssociatedVariables d M) :
    first.kernelOutputCoordinates global =
      second.kernelOutputCoordinates global := by
  exact Prod.ext (outgoingPhasePair_eq_of_direct direct global.1) rfl

theorem kernelInputCoordinates_eq_branchSwap_of_simultaneouslySwapped
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (source : ℝ × Definition73AllEdgePhaseConfiguration d M) :
    first.kernelInputCoordinates source =
      definition73LocalIncomingBranchSwap d
        (second.kernelInputCoordinates source) := by
  rw [definition73LocalIncomingBranchSwap_apply]
  exact Prod.ext rfl
    (incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped source.2)

theorem kernelOutputCoordinates_eq_branchSwap_of_simultaneouslySwapped
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (global : Definition73AllEdgeRealAssociatedVariables d M) :
    first.kernelOutputCoordinates global =
      definition73LocalPhaseTimeBranchSwap d
        (second.kernelOutputCoordinates global) := by
  rw [definition73LocalPhaseTimeBranchSwap_apply]
  exact Prod.ext
    (outgoingPhasePair_eq_swap_of_simultaneouslySwapped swapped global.1) rfl

/-! ## The existing local phase--time fiber at literal atom inputs -/

/-- Evaluate the existing strict-incoming phase--time kernel at the actual
incoming edge phases displayed by one atom presentation.  This is still only
one local fiber and does not write its output into the global edge carrier. -/
def phaseTimeRegularContactFiber {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (source : ℝ × Definition73AllEdgePhaseConfiguration d M) :
    Measure ((PhasePoint d × PhasePoint d) × ℝ) :=
  definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
    (presentation.kernelInputCoordinates source)

theorem phaseTimeRegularContactFiber_eq_of_direct {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (direct : Direct first second)
    (source : ℝ × Definition73AllEdgePhaseConfiguration d M) :
    first.phaseTimeRegularContactFiber source =
      second.phaseTimeRegularContactFiber source := by
  unfold phaseTimeRegularContactFiber
  rw [kernelInputCoordinates_eq_of_direct direct source]

theorem phaseTimeRegularContactFiber_eq_map_of_simultaneouslySwapped
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (source : ℝ × Definition73AllEdgePhaseConfiguration d M) :
    first.phaseTimeRegularContactFiber source =
      (second.phaseTimeRegularContactFiber source).map
        (definition73LocalPhaseTimeBranchSwap d) := by
  unfold phaseTimeRegularContactFiber kernelInputCoordinates
  rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped source.2]
  exact definition73PhaseTimeRegularContactKernel_branchSwap
    (M.atomKind atom) source.1 (second.incomingPhasePair source.2)

/-- For any two literal presentations at one well-formed atom, the resulting
local fibers are equal directly or related by the unique simultaneous branch
swap.  This is an atom-local covariance dichotomy, not global presentation
independence. -/
theorem phaseTimeRegularContactFiber_eq_or_eq_map
    {d : ℕ} (hpath : M.LinePathWellFormed)
    (first second : M.Definition73AtomBranchPresentation atom)
    (source : ℝ × Definition73AllEdgePhaseConfiguration d M) :
    first.phaseTimeRegularContactFiber source =
        second.phaseTimeRegularContactFiber source ∨
      first.phaseTimeRegularContactFiber source =
        (second.phaseTimeRegularContactFiber source).map
          (definition73LocalPhaseTimeBranchSwap d) := by
  rcases direct_or_simultaneouslySwapped hpath first second with
    direct | swapped
  · exact Or.inl (phaseTimeRegularContactFiber_eq_of_direct direct source)
  · exact Or.inr
      (phaseTimeRegularContactFiber_eq_map_of_simultaneouslySwapped
        swapped source)

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
