module

public import Boltzmann.Molecule.PhysicalCollisionWordLayers
public import Boltzmann.Molecule.Governing

/-!
# Literal positive Footnote-6 layers of a physical collision word

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.8 and 3.15--3.17,
including COMPLETE Footnote 6, printed pages 25--30. On a supplied positive
band (ell-1) * tau < query <= ell * tau, keep the ORIGINAL raw word and
all physical particle lines, and choose min ell (max 1 (ceil (time/tau))).
Earlier layers have their original closed windows; the last layer ends at
the actual query. Both grid ties and time zero are retained.

Clipping gives valid layer data without storing query or event-bound proofs.
Chronological actual times prove the complete molecule well-formedness.
The prescribed event-window theorem uses only the actual event upper bound;
the separately supplied corrected band is retained by an exact band reader.
Every line has lifespan [1,ell+1], all ends remain free, all atoms are C,
and initial links remain empty, exactly on the existing raw carriers.

This is an existence construction for POSITIVE layer counts, not uniqueness
of layers/links, a trajectory reduction, a governing oracle, or a construction of
the separate zero-time interface. No strict-domain or AE claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped NNReal

noncomputable section

/-- The existing chosen closed layer, clipped only at the final positive layer. -/
def physicalCollisionWordPrescribedLayer
    (tau : PositiveLayerWidth) (ell : ℕ) (time : ℝ≥0) : ℕ :=
  min ell (physicalCollisionWordClosedLayer tau time)

/-- Clipping preserves the actual chronological layer order. -/
theorem physicalCollisionWordPrescribedLayer_mono (tau : PositiveLayerWidth) (ell : ℕ) :
    Monotone (physicalCollisionWordPrescribedLayer tau ell) := by
  intro first second ordered
  exact min_le_min le_rfl (physicalCollisionWordClosedLayer_mono tau ordered)

/-- Every nonnegative time has a physical layer in [1,ell], without a time bound. -/
theorem physicalCollisionWordPrescribedLayer_bounds
    (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth) (time : ℝ≥0) :
    1 ≤ physicalCollisionWordPrescribedLayer tau ell time ∧
      physicalCollisionWordPrescribedLayer tau ell time ≤ ell :=
  ⟨le_min ellPositive (le_max_left _ _), min_le_left _ _⟩

/-- Before the original grid horizon the clipping does not change the chosen layer. -/
theorem physicalCollisionWordPrescribedLayer_eq_closedLayer
    (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth) (time : ℝ≥0)
    (bounded : time ≤ (ell : ℝ≥0) * tau.1) :
    physicalCollisionWordPrescribedLayer tau ell time =
      physicalCollisionWordClosedLayer tau time :=
  min_eq_right (physicalCollisionWordClosedLayer_bounds ell ellPositive tau time bounded).2

/-- Every event in the corrected prefix band uses its original closed layer;
the final-layer clamp is inactive on the actual history. -/
theorem physicalCollisionWordPrescribedLayer_eq_closedLayer_of_band
    (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth) (query time : ℝ≥0)
    (band : InPrescribedLayerBand ell tau.1 query) (bounded : time ≤ query) :
    physicalCollisionWordPrescribedLayer tau ell time = physicalCollisionWordClosedLayer tau time :=
  physicalCollisionWordPrescribedLayer_eq_closedLayer ell ellPositive tau time
    (bounded.trans band.upper)

variable {N : ℕ}
variable (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
variable (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
variable (eventTime : Fin word.length → ℝ≥0)

/-- Actual clipped layers on the SAME raw word, with every physical line a root. -/
def physicalCollisionWordPrescribedLayerData : LayerData (physicalCollisionWordRawIncidence word) where
  bounds := physicalCollisionWordLayerBounds ell ellPositive
  atomLayer atom :=
    ⟨physicalCollisionWordPrescribedLayer tau ell
      (eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom)),
      Finset.mem_Icc.mpr
        (physicalCollisionWordPrescribedLayer_bounds ell ellPositive tau _)⟩
  startLayer _ := (physicalCollisionWordLayerBounds ell ellPositive).bottom
  finishLayer _ := .rootSentinel

/-- Parent compatibility is derived from the genuine event-index order. -/
theorem physicalCollisionWordPrescribedLayerData_wellFormed
    (chronological : StrictMono eventTime) :
    (physicalCollisionWordPrescribedLayerData word ell ellPositive tau eventTime).WellFormed := by
  constructor
  · intro parent child related
    change physicalCollisionWordPrescribedLayer tau ell
        (eventTime ((physicalCollisionWordAtomEquivIdentity word).symm child)) ≤
      physicalCollisionWordPrescribedLayer tau ell
        (eventTime ((physicalCollisionWordAtomEquivIdentity word).symm parent))
    exact physicalCollisionWordPrescribedLayer_mono tau ell
      (chronological
        (physicalCollisionWordRawIncidence_eventIndex_lt_of_parent word parent child related)).le
  · intro atom line _incident
    change 1 ≤ physicalCollisionWordPrescribedLayer tau ell
        (eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom)) ∧ True
    exact ⟨(physicalCollisionWordPrescribedLayer_bounds ell ellPositive tau _).1, trivial⟩

/-- Full actual molecule data with unchanged raw incidence and no initial links. -/
def physicalCollisionWordPrescribedMoleculeData : MoleculeData where
  incidence := physicalCollisionWordRawIncidence word
  layers := physicalCollisionWordPrescribedLayerData word ell ellPositive tau eventTime
  links := physicalCollisionWordInitialLinks word

/-- Every original core well-formedness obligation follows from the word and chronology. -/
theorem physicalCollisionWordPrescribedMoleculeData_wellFormed
    (chronological : StrictMono eventTime) :
    (physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).WellFormed := by
  refine
    { linePathWellFormed := physicalCollisionWordRawIncidence_linePathWellFormed word
      atomsHaveTwoTopPorts := physicalCollisionWordRawIncidence_atomsHaveTwoTopPorts word
      atomsHaveTwoBottomPorts := physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts word
      parentAcyclic := physicalCollisionWordRawIncidence_parentAcyclic word
      layerWellFormed := physicalCollisionWordPrescribedLayerData_wellFormed
        word ell ellPositive tau eventTime chronological
      initialLinkWellFormed := ?_ }
  exact
    { linkEnds_injective := by
        intro first _second _equal
        exact (Identity.equivFin first).elim0
      ellLo_eq_one := by intro _link; rfl
      endpoints_start_at_one := by
        intro link
        exact (Identity.equivFin link).elim0 }

/-- The prescribed extension is full and C-only on every original particle line. -/
theorem physicalCollisionWordPrescribedMoleculeData_full_C :
    (physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).IsFull ∧
      (physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).IsCMolecule :=
  ⟨physicalCollisionWordRawIncidence_isFull word,
    physicalCollisionWordRawIncidence_isCMolecule word⟩

/-- Event identities, all physical particles, and zero links are unchanged. -/
theorem physicalCollisionWordPrescribedMoleculeData_counts :
    (physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).incidence.atomCount =
        word.length ∧
      (physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).incidence.lineCount =
        N ∧
      (physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).incidence.linkCount =
        0 := ⟨rfl, rfl, rfl⟩

/-- Untouched particles also retain the literal root lifespan [1,ell+1]. -/
theorem physicalCollisionWordPrescribedMoleculeData_lifespan
    (line : (physicalCollisionWordRawIncidence word).Line) :
    ((physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).layers.startLayer
        line).1 = 1 ∧
      (physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).layers.finishLayer
        line = .rootSentinel ∧
      ((physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).layers.finishLayer
        line).endpointIndex = ell + 1 := ⟨rfl, rfl, rfl⟩

/-- Exact clipped layer at the SAME original event identity. -/
theorem physicalCollisionWordPrescribedMoleculeData_atomLayer (event : Fin word.length) :
    ((physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).layers.atomLayer
      (physicalCollisionWordAtomEquivIdentity word event)).1 =
        physicalCollisionWordPrescribedLayer tau ell (eventTime event) := by
  simp only [physicalCollisionWordPrescribedMoleculeData, physicalCollisionWordPrescribedLayerData,
    Equiv.symm_apply_apply]

/-- The actual supplied positive band is exactly the existing Footnote-6 band. -/
theorem physicalCollisionWordPrescribedMoleculeData_terminal_in_band (query : ℝ≥0)
    (band : InPrescribedLayerBand ell tau.1 query) :
    InPrescribedTerminalBand
      (physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime) tau.1 query :=
  band

/-- EXACT printed windows: ordinary closed windows below ell, and
[(ell-1)*tau,query] in the final layer. No boundary event is removed. -/
theorem physicalCollisionWordPrescribedMoleculeData_layer_time (query : ℝ≥0)
    (bounded : ∀ event, eventTime event ≤ query)
    (atom : (physicalCollisionWordRawIncidence word).Atom) :
    eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom) ∈
      prescribedLayerTimeWindow
        (physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime)
        tau.1 query
        ((physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).layers.atomLayer
          atom) := by
  let time := eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom)
  change time ∈ (if physicalCollisionWordPrescribedLayer tau ell time < ell then
    Set.Icc ((((physicalCollisionWordPrescribedLayer tau ell time - 1 : ℕ) : ℝ≥0) * tau.1))
      ((physicalCollisionWordPrescribedLayer tau ell time : ℝ≥0) * tau.1)
    else Set.Icc ((((ell - 1 : ℕ) : ℝ≥0) * tau.1)) query)
  by_cases earlier : physicalCollisionWordPrescribedLayer tau ell time < ell
  · rw [ite_eq_left earlier]
    have unclipped : physicalCollisionWordPrescribedLayer tau ell time =
        physicalCollisionWordClosedLayer tau time := by
      unfold physicalCollisionWordPrescribedLayer at earlier ⊢
      omega
    rw [unclipped]
    exact physicalCollisionWordClosedLayer_window tau time
  · rw [ite_eq_right earlier]
    have lowerIndex : ell - 1 ≤ physicalCollisionWordClosedLayer tau time - 1 := by
      unfold physicalCollisionWordPrescribedLayer at earlier
      omega
    have lower : (((ell - 1 : ℕ) : ℝ≥0) * tau.1) ≤
        (((physicalCollisionWordClosedLayer tau time - 1 : ℕ) : ℝ≥0) * tau.1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast lowerIndex) (show 0 ≤ tau.1 from bot_le)
    exact ⟨lower.trans (physicalCollisionWordClosedLayer_window tau time).1, bounded _⟩

/-- Literal original physical labels, without a layer-dependent permutation. -/
def physicalCollisionWordPrescribedMoleculeLineLabeling :
    NormalizedLineLabeling
      (physicalCollisionWordPrescribedMoleculeData word ell ellPositive tau eventTime).incidence :=
  (physicalCollisionWordLineEquivIdentity word).symm

/-- The line naming reads the SAME physical particle. -/
theorem physicalCollisionWordPrescribedMoleculeLineLabeling_naming (particle : Fin N) :
    physicalCollisionWordPrescribedMoleculeLineLabeling word ell ellPositive tau eventTime
      (physicalCollisionWordLineEquivIdentity word particle) = particle :=
  (physicalCollisionWordLineEquivIdentity word).symm_apply_apply particle

end

end Boltzmann.Molecule
