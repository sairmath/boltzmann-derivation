module

public import Boltzmann.Molecule.PhysicalCollisionWordLinePath
public import Boltzmann.Molecule.PhysicalCollisionWordParentOrder
public import Boltzmann.Molecule.AssociatedTransport
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Closed layers and full molecule data of a physical collision word

Locked source: arXiv:2408.07818v3, Definitions 3.1 and 3.8, printed
pages 25--28. The literal raw word retains every physical particle, every
original event identity, and all isolated lines. We extend it by the chosen
closed layer `max 1 (ceil (time / tau))`, lifespan `[1, ell+1]` on EVERY line,
and no initial links. The complete core well-formedness proof derives parent
layer compatibility from the actual event-index order; it does not assume it.

This is an existence construction, not uniqueness of links, lifespans, or
closed layer choices. Zero and grid-boundary events are allowed. In particular
the closed window theorem is NOT membership in Definition 7.3's strict time
domain. No trajectory reduction, history oracle, or almost-everywhere claim
is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped NNReal

noncomputable section

/-- A chosen physical layer for a nonnegative event time. Positive grid
times use the band ending at that time; zero uses layer one. -/
def physicalCollisionWordClosedLayer (tau : PositiveLayerWidth) (time : ℝ≥0) : ℕ :=
  max 1 (Nat.ceil ((time : ℝ) / (tau.1 : ℝ)))

/-- The chosen closed layer is monotone in the original time. -/
theorem physicalCollisionWordClosedLayer_mono (tau : PositiveLayerWidth) :
    Monotone (physicalCollisionWordClosedLayer tau) := by
  intro first second ordered
  apply max_le_max_left
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right (show (first : ℝ) ≤ (second : ℝ) from ordered)
    (show 0 ≤ (tau.1 : ℝ) from tau.1.2)

/-- Every time in the original closed horizon gets a genuine physical layer. -/
theorem physicalCollisionWordClosedLayer_bounds (ell : ℕ) (ellPositive : 1 ≤ ell)
    (tau : PositiveLayerWidth) (time : ℝ≥0)
    (bounded : time ≤ (ell : ℝ≥0) * tau.1) :
    1 ≤ physicalCollisionWordClosedLayer tau time ∧
      physicalCollisionWordClosedLayer tau time ≤ ell := by
  have tauPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
  have boundedReal : (time : ℝ) ≤ (ell : ℝ) * (tau.1 : ℝ) := by
    exact_mod_cast bounded
  refine ⟨le_max_left _ _, max_le ellPositive ?_⟩
  exact Nat.ceil_le.mpr ((div_le_iff₀ tauPositive).mpr boundedReal)

/-- Literal closed band inequalities, including time zero and all grid ties. -/
theorem physicalCollisionWordClosedLayer_window (tau : PositiveLayerWidth) (time : ℝ≥0) :
    (((physicalCollisionWordClosedLayer tau time - 1 : ℕ) : ℝ≥0) * tau.1 ≤ time) ∧
      time ≤ (physicalCollisionWordClosedLayer tau time : ℝ≥0) * tau.1 := by
  have tauPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
  constructor
  · by_cases small : Nat.ceil ((time : ℝ) / (tau.1 : ℝ)) ≤ 1
    · have layerOne : physicalCollisionWordClosedLayer tau time = 1 := max_eq_left small
      rw [layerOne]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
      exact bot_le
    · have nonzero : Nat.ceil ((time : ℝ) / (tau.1 : ℝ)) ≠ 0 := by omega
      have layerCeil : physicalCollisionWordClosedLayer tau time =
          Nat.ceil ((time : ℝ) / (tau.1 : ℝ)) := max_eq_right (by omega)
      have lower : ((Nat.ceil ((time : ℝ) / (tau.1 : ℝ)) - 1 : ℕ) : ℝ) <
          (time : ℝ) / (tau.1 : ℝ) :=
        ((Nat.ceil_eq_iff (a := (time : ℝ) / (tau.1 : ℝ)) nonzero).mp rfl).1
      have lowerReal :
          ((Nat.ceil ((time : ℝ) / (tau.1 : ℝ)) - 1 : ℕ) : ℝ) * (tau.1 : ℝ) ≤
            (time : ℝ) := ((lt_div_iff₀ tauPositive).mp lower).le
      rw [layerCeil]
      exact_mod_cast lowerReal
  · have ceilLe : (Nat.ceil ((time : ℝ) / (tau.1 : ℝ)) : ℝ) ≤
        (physicalCollisionWordClosedLayer tau time : ℝ) := by
      exact_mod_cast (le_max_right 1 (Nat.ceil ((time : ℝ) / (tau.1 : ℝ))))
    have upperReal : (time : ℝ) ≤
        (physicalCollisionWordClosedLayer tau time : ℝ) * (tau.1 : ℝ) :=
      (div_le_iff₀ tauPositive).mp ((Nat.le_ceil _).trans ceilLe)
    exact_mod_cast upperReal

/-- The fixed ORIGINAL physical layer interval `[1, ell]`. -/
def physicalCollisionWordLayerBounds (ell : ℕ) (ellPositive : 1 ≤ ell) : LayerBounds :=
  ⟨1, ell, ellPositive⟩

variable {N : ℕ}
variable (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})

/-- Empty links on the unchanged zero-link raw carrier. -/
def physicalCollisionWordInitialLinks : InitialLinkData (physicalCollisionWordRawIncidence word) where
  linkEnds link := (Identity.equivFin link).elim0

variable (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
variable (eventTime : Fin word.length → ℝ≥0)
variable (bounded : ∀ event, eventTime event ≤ (ell : ℝ≥0) * tau.1)

/-- Chosen closed event layers, with every original physical line a root
whose lifespan starts at one. No ordering assumption is stored as data. -/
def physicalCollisionWordLayerData : LayerData (physicalCollisionWordRawIncidence word) where
  bounds := physicalCollisionWordLayerBounds ell ellPositive
  atomLayer atom :=
    ⟨physicalCollisionWordClosedLayer tau
      (eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom)), by
      exact Finset.mem_Icc.mpr
        (physicalCollisionWordClosedLayer_bounds ell ellPositive tau _ (bounded _))⟩
  startLayer _ := (physicalCollisionWordLayerBounds ell ellPositive).bottom
  finishLayer _ := .rootSentinel

/-- Parent layer order and every atom's lifespan membership are derived. -/
theorem physicalCollisionWordLayerData_wellFormed (chronological : StrictMono eventTime) :
    (physicalCollisionWordLayerData word ell ellPositive tau eventTime bounded).WellFormed := by
  constructor
  · intro parent child related
    change physicalCollisionWordClosedLayer tau
        (eventTime ((physicalCollisionWordAtomEquivIdentity word).symm child)) ≤
      physicalCollisionWordClosedLayer tau
        (eventTime ((physicalCollisionWordAtomEquivIdentity word).symm parent))
    exact physicalCollisionWordClosedLayer_mono tau
      (chronological
        (physicalCollisionWordRawIncidence_eventIndex_lt_of_parent word parent child related)).le
  · intro atom line _incident
    change 1 ≤ physicalCollisionWordClosedLayer tau
        (eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom)) ∧ True
    exact ⟨le_max_left _ _, trivial⟩

/-- Genuine molecule data on the literal raw word, not a renamed carrier. -/
def physicalCollisionWordMoleculeData : MoleculeData where
  incidence := physicalCollisionWordRawIncidence word
  layers := physicalCollisionWordLayerData word ell ellPositive tau eventTime bounded
  links := physicalCollisionWordInitialLinks word

/-- All Definition 3.1 core obligations are proved from the word and times. -/
theorem physicalCollisionWordMoleculeData_wellFormed (chronological : StrictMono eventTime) :
    (physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).WellFormed := by
  refine
    { linePathWellFormed := physicalCollisionWordRawIncidence_linePathWellFormed word
      atomsHaveTwoTopPorts := physicalCollisionWordRawIncidence_atomsHaveTwoTopPorts word
      atomsHaveTwoBottomPorts := physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts word
      parentAcyclic := physicalCollisionWordRawIncidence_parentAcyclic word
      layerWellFormed := physicalCollisionWordLayerData_wellFormed word ell ellPositive tau
        eventTime bounded chronological
      initialLinkWellFormed := ?_ }
  exact
    { linkEnds_injective := by
        intro first _second _equal
        exact (Identity.equivFin first).elim0
      ellLo_eq_one := by intro _link; rfl
      endpoints_start_at_one := by
        intro link
        exact (Identity.equivFin link).elim0 }

/-- The complete extension is full and C-only, with no deleted particles. -/
theorem physicalCollisionWordMoleculeData_full_C :
    (physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).IsFull ∧
      (physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).IsCMolecule :=
  ⟨physicalCollisionWordRawIncidence_isFull word,
    physicalCollisionWordRawIncidence_isCMolecule word⟩

/-- Original events, all physical particles, and absence of links are literal. -/
theorem physicalCollisionWordMoleculeData_counts :
    (physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).incidence.atomCount =
        word.length ∧
      (physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).incidence.lineCount =
        N ∧
      (physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).incidence.linkCount =
        0 := ⟨rfl, rfl, rfl⟩

/-- All lines, including untouched ones, have the chosen ORIGINAL lifespan. -/
theorem physicalCollisionWordMoleculeData_lifespan
    (line : (physicalCollisionWordRawIncidence word).Line) :
    ((physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).layers.startLayer
        line).1 = 1 ∧
      (physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).layers.finishLayer
        line = .rootSentinel ∧
      ((physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).layers.finishLayer
        line).endpointIndex = ell + 1 := ⟨rfl, rfl, rfl⟩

/-- The molecule's horizon is exactly the originally supplied `ell * tau`. -/
theorem physicalCollisionWordMoleculeData_horizon :
    reductionHorizon (physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded)
      tau.1 = (ell : ℝ≥0) * tau.1 := rfl

/-- Exact chosen layer at the SAME original event identity. -/
theorem physicalCollisionWordMoleculeData_atomLayer (event : Fin word.length) :
    ((physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).layers.atomLayer
      (physicalCollisionWordAtomEquivIdentity word event)).1 =
        physicalCollisionWordClosedLayer tau (eventTime event) := by
  simp only [physicalCollisionWordMoleculeData, physicalCollisionWordLayerData,
    Equiv.symm_apply_apply]

/-- Definition 3.8's actual CLOSED layer-window obligation, with no discarded ties. -/
theorem physicalCollisionWordMoleculeData_layer_time
    (atom : (physicalCollisionWordRawIncidence word).Atom) :
    eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom) ∈
      layerTimeWindow tau.1
        ((physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).layers.atomLayer
          atom) :=
  physicalCollisionWordClosedLayer_window tau _

/-- The original physical particle labels on the SAME full line carrier. -/
def physicalCollisionWordMoleculeLineLabeling :
    NormalizedLineLabeling
      (physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).incidence :=
  (physicalCollisionWordLineEquivIdentity word).symm

/-- No permutation of physical particle labels is introduced. -/
theorem physicalCollisionWordMoleculeLineLabeling_naming (particle : Fin N) :
    physicalCollisionWordMoleculeLineLabeling word ell ellPositive tau eventTime bounded
      (physicalCollisionWordLineEquivIdentity word particle) = particle :=
  (physicalCollisionWordLineEquivIdentity word).symm_apply_apply particle

end

end Boltzmann.Molecule
