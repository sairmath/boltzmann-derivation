module

public import Boltzmann.Estimates.ActualOriginalEdgePositionTube

/-!
# A fixed original-clock radius for the actual one-sector spatial tube

The actual original-edge tube uses the existing general C/O serial join.
This module bounds its radius by the original finite time horizon.

The original whole strict real time domain gives nonnegative signed clocks
and the bound `|t_atom| <= (original ellHi : Real) * tau`. The certified
complete original line has a fixed finite atom count, including zero on an
empty line. Its clock sum is therefore bounded independently of the state.
The literal original-bottom start is bounded by the same original horizon.

Combining these facts with C2485 gives original per-edge position boxes with
the SAME original alpha centers and a state-independent radius. There is no
replacement of an absolute clock by one layer width, no new horizon premise,
and no claim of free-reader transport or finite native-word mass.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualOriginalClockHorizon

open Classical Boltzmann.Kinetic Boltzmann.Molecule
open RawIncidence ActualBottomSectorTrace ActualOriginalEdgePositionTube
open scoped NNReal

noncomputable section

/-- The original physical upper-layer endpoint, with its literal real cast. -/
def originalClockHorizon (data : MoleculeData) (tau : PositiveLayerWidth) : ℝ :=
  (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)

private theorem abs_original_time_le_horizon
    (data : MoleculeData) (tau : PositiveLayerWidth)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (times : Definition73RealAtomTimes data.incidence)
    (domain : times ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (atom : data.incidence.Atom) :
    |times atom| ≤ originalClockHorizon data tau := by
  have nonnegative : 0 ≤ times atom :=
    (mem_definition73NonnegativeTimeOrthant_iff.mp
      (definition73RealAssociatedTimeDomain_subset_nonnegativeOrthant
        data.layers tau lowest domain)) atom
  rw [abs_of_nonneg nonnegative]
  exact (domain.1 atom).2.le.trans
    (mul_le_mul_of_nonneg_right
      (by exact_mod_cast AtomLayer.le_upper (data.layers.atomLayer atom))
      (NNReal.coe_nonneg tau.1))

/-- The atom length of the EXISTING complete nodup original-line traversal.
It depends on the original line certificate, never on its phases or clocks. -/
def originalLineAtomCount {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (line : M.Line) : ℕ :=
  if empty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd then 0
  else (hpath.definition73CertifiedLineTraversal line empty).2.1.atoms.length

/-- Every complete original line clock sum is bounded by its actual fixed
finite path length times the ORIGINAL upper-layer horizon. The empty-line
arm is exactly zero on both sides, with its singleton edge retained. -/
theorem original_line_clock_sum_le_horizon
    (data : MoleculeData) (hpath : data.incidence.LinePathWellFormed)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (times : Definition73RealAtomTimes data.incidence)
    (domain : times ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (line : data.incidence.Line) :
    originalLineClockSum hpath times line ≤
      (originalLineAtomCount hpath line : ℝ) * originalClockHorizon data tau := by
  by_cases empty :
      data.incidence.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · simp only [originalLineClockSum, originalLineAtomCount, dite_eq_left empty,
      Nat.cast_zero, zero_mul, le_refl]
  · let chosen := hpath.definition73CertifiedLineTraversal line empty
    have sumBound := List.sum_le_length_nsmul
      (chosen.2.1.atoms.map fun atom => |times atom|)
      (originalClockHorizon data tau) (by
        intro value member
        obtain ⟨atom, _, rfl⟩ := List.mem_map.mp member
        exact abs_original_time_le_horizon data tau lowest times domain atom)
    simpa only [originalLineClockSum, originalLineAtomCount, dite_eq_right empty,
      traversalClockSum, List.length_map, nsmul_eq_mul] using sumBound

/-- The literal original bottom start, including an empty bottom end, is
bounded by the same original horizon. The natural predecessor is kept
exactly as in Definition 7.3 and no root sentinel is treated as a layer. -/
theorem original_bottom_start_abs_le_horizon
    (data : MoleculeData) (tau : PositiveLayerWidth)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (bottom : data.incidence.BottomEnd) :
    |(definition73BottomEndStartTime lowest tau bottom : ℝ)| ≤
      originalClockHorizon data tau := by
  rw [abs_of_nonneg (NNReal.coe_nonneg _)]
  have layerBound : (data.layers.startLayerOfBottomEnd bottom).1 - 1 ≤
      data.layers.bounds.ellHi :=
    (Nat.sub_le _ _).trans (AtomLayer.le_upper (data.layers.startLayerOfBottomEnd bottom))
  change (((((data.layers.startLayerOfBottomEnd bottom).1 - 1 : ℕ) : ℝ≥0) *
    tau.1 : ℝ≥0) : ℝ) ≤ (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  rw [NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast layerBound) (NNReal.coe_nonneg tau.1)

/-- An actual fixed line radius: original layer horizon, original complete
path length, and the SAME speed cap. It has no state or alpha argument. -/
def originalLineTubeRadius (d : ℕ) (data : MoleculeData)
    (hpath : data.incidence.LinePathWellFormed) (tau : PositiveLayerWidth)
    (L : ℝ) (line : data.incidence.Line) : ℝ :=
  Real.sqrt (d : ℝ) + originalClockHorizon data tau * L +
    2 * L * ((originalLineAtomCount hpath line : ℝ) * originalClockHorizon data tau)

theorem originalLineTubeRadius_nonneg (d : ℕ)
    (data : MoleculeData) (hpath : data.incidence.LinePathWellFormed)
    (tau : PositiveLayerWidth) (L : ℝ) (hL : 0 ≤ L)
    (line : data.incidence.Line) :
    0 ≤ originalLineTubeRadius d data hpath tau L line := by
  unfold originalLineTubeRadius originalClockHorizon
  positivity

/-- C855's SAME original literal-minus sector, full strict signed-clock
domain and regular C/O contact imply fixed boxes on EVERY ORIGINAL edge.
The center remains the original bottom alpha on the edge's own original
line. No free-child center, support premise or extra horizon is introduced. -/
theorem original_edge_position_fixed_tube_of_sector {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (hpath : data.incidence.LinePathWellFormed)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet ctx.parameters.epsilon)
    (sector : state ∈ originalBottomCellSector ctx data lowest alpha)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau)
    (L : ℝ) (hL : 0 ≤ L)
    (cap : ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L)
    (edge : data.incidence.Edge) :
    ‖(state.1 edge).1 - latticePosition
      (alpha (hpath.lineEnds.bottomEndOf (data.incidence.lineOfEdge edge)))‖ ≤
        originalLineTubeRadius d data hpath ctx.parameters.tau L
          (data.incidence.lineOfEdge edge) := by
  let line := data.incidence.lineOfEdge edge
  let bottom := hpath.lineEnds.bottomEndOf line
  have original := original_edge_position_tube_of_sector ctx data hpath lowest
    alpha presentations state hregular sector L hL cap edge
  apply original.trans
  change (Real.sqrt (d : ℝ) + |(definition73BottomEndStartTime lowest ctx.parameters.tau bottom : ℝ)| * L) +
      2 * L * originalLineClockSum hpath state.2 line ≤
    (Real.sqrt (d : ℝ) + originalClockHorizon data ctx.parameters.tau * L) +
      2 * L * ((originalLineAtomCount hpath line : ℝ) *
        originalClockHorizon data ctx.parameters.tau)
  exact add_le_add
    (add_le_add (le_refl (Real.sqrt (d : ℝ))) (mul_le_mul_of_nonneg_right
      (original_bottom_start_abs_le_horizon data ctx.parameters.tau lowest bottom) hL))
    (mul_le_mul_of_nonneg_left
      (original_line_clock_sum_le_horizon data hpath ctx.parameters.tau lowest
        state.2 domain line) (mul_nonneg (by norm_num) hL))

end

end Boltzmann.Estimates.ActualOriginalClockHorizon
