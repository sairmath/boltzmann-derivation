module

public import Boltzmann.Estimates.ActualFreeOriginalPositionTube

/-!
# Pointwise descent of actual edgewise spatial boxes

The actual original-position tube supplies the production free-edge
reader used to transport current boxes below.

The centers and radii are fields on the CURRENT source's literal edges.
An actual free edge inherits exactly the fields of the original star it
reads. Every free edge is a star by inherited fullness, including empty
edges. No new center, radius, bottom identification or spatial law is used.

This transports a supplied current box TEST pointwise, not a supplied
kernel-support assertion. Iteration uses ordinary composition with each
actual originalFreeEdge map; it does not replace a transported box by a
child bottom-cell sector. The first physical sector-to-box producer remains
C2487. No finite mass, kernel law, trace or whole-word claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualFreeSpatialBoxDescent

open Classical Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutPhaseReader
open ActualGeneralFreeFullness ActualNativeKeptFreeReadback
open ActualFreeOriginalPositionTube
open scoped ENNReal

noncomputable section

/-- The actual all-edge position test with fixed edge-indexed fields.
No nonnegative-radius or support hypothesis is baked into this set. -/
def edgePositionBox {d : ℕ} (M : RawIncidence)
    (center : M.Edge → Position d) (radius : M.Edge → ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state | ∀ edge : M.Edge, ‖(state.1 edge).1 - center edge‖ ≤ radius edge}

variable (data : MoleculeData) (wf : data.WellFormed)
  (cut : Finset data.incidence.Atom) (full : data.IsFull)

local notation "Free" =>
  MoleculeData.incidence (generalCutOutputData data wf cut true)

private theorem freeReader_phase_original {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : (Free).Edge) :
    (freeReader data wf cut d state).1 edge =
      state.1 (originalFreeEdge data wf cut full edge) := by
  let star : Definition73StarEdge Free :=
    (definition73FullStarEdgeEquiv
      (generalCutOutput_free_isFull data wf cut full)).symm edge
  have star_val : star.val = edge := rfl
  have read := generalCutPhaseReader_star wf.linePathWellFormed
    wf.parentAcyclic cut d state.1
    (generalCutOutputStarSumEquiv data wf cut (Sum.inl star))
  change (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic cut d state.1)
      (generalCutOutputEdgeEquiv data wf cut true edge).val =
    state.1 (generalCutOutputOriginalStarSumEquiv data wf cut (Sum.inl star)).val
  rw [generalCutOutputStarSumEquiv_inl_val, star_val] at read
  exact read

/-- Every literal free-output edge obeys the pullback of the CURRENT box.
The only premise is membership in the actual source box; the transport law
is proved from the full-free STAR reader for every original raw state. -/
theorem freeReader_mem_pullback_positionBox {d : ℕ}
    (center : data.incidence.Edge → Position d) (radius : data.incidence.Edge → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (member : state ∈ edgePositionBox data.incidence center radius) :
    freeReader data wf cut d state ∈ edgePositionBox (Free)
      (center ∘ originalFreeEdge data wf cut full)
      (radius ∘ originalFreeEdge data wf cut full) := by
  intro edge
  change ‖((freeReader data wf cut d state).1 edge).1 -
      center (originalFreeEdge data wf cut full edge)‖ ≤
    radius (originalFreeEdge data wf cut full edge)
  rw [freeReader_phase_original data wf cut full state edge]
  exact member (originalFreeEdge data wf cut full edge)

/-- Insert the derived pullback indicator without dropping or renaming
the original box test. This pointwise equality needs no kernel or AE law. -/
theorem positionBox_indicator_eq_free_mul {d : ℕ}
    (center : data.incidence.Edge → Position d) (radius : data.incidence.Edge → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (edgePositionBox data.incidence center radius).indicator (fun _ => (1 : ℝ≥0∞)) state =
      (edgePositionBox (Free) (center ∘ originalFreeEdge data wf cut full)
        (radius ∘ originalFreeEdge data wf cut full)).indicator (fun _ => (1 : ℝ≥0∞))
          (freeReader data wf cut d state) *
        (edgePositionBox data.incidence center radius).indicator (fun _ => (1 : ℝ≥0∞)) state := by
  by_cases member : state ∈ edgePositionBox data.incidence center radius
  · have inherited := freeReader_mem_pullback_positionBox data wf cut full
      center radius state member
    rw [Set.indicator_of_mem member, Set.indicator_of_mem inherited, mul_one]
  · rw [Set.indicator_of_notMem member, mul_zero]

end

end Boltzmann.Estimates.ActualFreeSpatialBoxDescent
