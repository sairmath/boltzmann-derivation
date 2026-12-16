module

public import Boltzmann.Molecule.Definition73AssembledOvSegmentLinearPiece
public import Boltzmann.Molecule.TrajectoryPieceIntervalMaximality
public import Boltzmann.Molecule.MaximalOvSegmentCollisionBoundaries
public import Boltzmann.Molecule.Definition73AssembledCollisionIncidence
public import Boltzmann.Molecule.Definition73AssembledTrajectoryRegularity

/-!
# Genuine maximality of the actual general ov-segment pieces

Locked source: arXiv:2408.07818v3, Definition 3.1(4), Definitions
3.7--3.8, equations (7.3)--(7.4) and Remark 7.4(1), printed pages
26--28 and 64--65. The actual piece constructed on each original
maximal-ov-segment cell is globally maximal for complete regular C/O data.

The existing ordered-segment equivalence supplies the original first and
last edges. Their membership in the exact represented class supplies the
same normalized particle as the chosen original member edge. Maximality of
that original ordered segment forces any outer incident atom to be C;
the actual collision-incidence theorem then derives this particle's jump.
No boundary atom or collision kind is supplied as an extra hypothesis.

The proved outer-incidence cell reader and same-side atom uniqueness
identify the four possible carriers: univ, Iic, Ioi or Ioc. These are
temporal cases, not the three constructors of the raw edge-form type.
For Ioc the actual piece's nonempty carrier proves strict endpoint order.
The genuine interval-extension lemmas derive global maximality from the
actual jumps and actual assembled left continuity. The carrier is never
truncated to the horizon; zero-time incoming and horizon-time outgoing
pieces retain their original conventions.

Positive diameter, complete regularity, strict parent order, explicit
time injectivity and the original closed horizon bounds remain. There is
no global C-only law, phase-alignment premise, assumed maximality, piece
bijection, associated reduction, prescribed dynamics or Proposition 7.5
claim. Arbitrary grazing O-data are not substituted for regular data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem isMaximal_of_actual_ovSegment_cell
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) (horizon : ℝ≥0)
    (htimes : ∀ atom, 0 ≤ state.2 atom ∧ state.2 atom ≤ (horizon : ℝ))
    (segment : M.MaximalOvSegment) (edge : M.Edge) (member : edge ∈ segment.1)
    (piece : TrajectoryLinearPiece
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon)
    (particleEq : piece.particle = labels (M.lineOfEdge edge))
    (carrierEq : piece.times = definition73OvSegmentTimeCell state.2 segment) :
    piece.IsMaximal := by
  let gamma := hpath.definition73AssembledTrajectory labels state.1 state.2
  let oriented := ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv hpath).symm segment).1
  have maximal : oriented.IsMaximal :=
    ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv hpath).symm segment).2
  have bridge : oriented.edges.toFinset = segment.1 :=
    RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv_symm_toFinset hpath segment
  have firstMember : oriented.firstEdge ∈ segment.1 := by
    rw [← bridge]
    exact List.mem_toFinset.mpr oriented.firstEdge_mem
  have lastMember : oriented.lastEdge ∈ segment.1 := by
    rw [← bridge]
    exact List.mem_toFinset.mpr oriented.lastEdge_mem
  have owner (other : M.Edge) (otherMember : other ∈ segment.1) :
      M.lineOfEdge other = M.lineOfEdge edge :=
    M.lineOfEdge_eq_of_sameMaximalOvSegment
      (M.sameMaximalOvSegment_of_mem_maximalOvSegment segment otherMember member)
  have boundaryJump (atom : M.Atom) (side : Side) (boundary : M.Edge)
      (boundaryMember : boundary ∈ segment.1)
      (incidence : M.EdgeAtAtomOnSide atom side boundary)
      (kind : M.atomKind atom = .C) :
      VelocityDiscontinuousAt gamma piece.particle ⟨state.2 atom, (htimes atom).1⟩ := by
    have participation :=
      (hpath.particleParticipates_definition73AssembledTrajectory_iff_incidence
        labels hepsilon state hinjective horder (presentations atom) kind
        (hregular atom) (htimes atom).1 (M.lineOfEdge edge) side).mpr
          ⟨boundary, incidence, owner boundary boundaryMember⟩
    obtain ⟨other, normal, collision⟩ := participation
    rw [particleEq]
    exact collision.discontinuities.first
  have leftContinuous (query : ℝ≥0) :
      VelocityLeftContinuousAt gamma piece.particle query :=
    hpath.velocityLeftContinuousAt_definition73AssembledTrajectory
      labels state.1 state.2 piece.particle query
  have bounds (query : ℝ≥0) :
      query ∈ piece.times ↔
        (∀ atom, M.EdgeAtAtomOnSide atom .top oriented.firstEdge →
          state.2 atom < (query : ℝ)) ∧
        (∀ atom, M.EdgeAtAtomOnSide atom .bottom oriented.lastEdge →
          (query : ℝ) ≤ state.2 atom) := by
    rw [carrierEq]
    exact hpath.mem_definition73OvSegmentTimeCell_iff_outerIncidences
      state.2 horder segment query
  by_cases lowerExists : ∃ atom, M.EdgeAtAtomOnSide atom .top oriented.firstEdge
  · obtain ⟨lowerAtom, lowerIncidence⟩ := lowerExists
    let lower : ℝ≥0 := ⟨state.2 lowerAtom, (htimes lowerAtom).1⟩
    have lowerJump : VelocityDiscontinuousAt gamma piece.particle lower :=
      boundaryJump lowerAtom .top oriented.firstEdge firstMember lowerIncidence
        (maximal.atomKind_eq_C_of_top_incidence_firstEdge hpath lowerIncidence)
    have lowerRead (query : ℝ≥0) :
        (∀ atom, M.EdgeAtAtomOnSide atom .top oriented.firstEdge →
          state.2 atom < (query : ℝ)) ↔ lower < query := by
      constructor
      · intro conditions
        exact conditions lowerAtom lowerIncidence
      · intro condition atom incidence
        change state.2 lowerAtom < (query : ℝ) at condition
        have equal := hpath.eq_atom_of_edgeAtAtomOnSide incidence lowerIncidence
        simpa only [equal] using condition
    by_cases upperExists : ∃ atom, M.EdgeAtAtomOnSide atom .bottom oriented.lastEdge
    · obtain ⟨upperAtom, upperIncidence⟩ := upperExists
      let upper : ℝ≥0 := ⟨state.2 upperAtom, (htimes upperAtom).1⟩
      have upperJump : VelocityDiscontinuousAt gamma piece.particle upper :=
        boundaryJump upperAtom .bottom oriented.lastEdge lastMember upperIncidence
          (maximal.atomKind_eq_C_of_bottom_incidence_lastEdge hpath upperIncidence)
      have upperRead (query : ℝ≥0) :
          (∀ atom, M.EdgeAtAtomOnSide atom .bottom oriented.lastEdge →
            (query : ℝ) ≤ state.2 atom) ↔ query ≤ upper := by
        constructor
        · intro conditions
          exact conditions upperAtom upperIncidence
        · intro condition atom incidence
          change (query : ℝ) ≤ state.2 upperAtom at condition
          have equal := hpath.eq_atom_of_edgeAtAtomOnSide incidence upperIncidence
          simpa only [equal] using condition
      have carrier : piece.times = Ioc lower upper := by
        ext query
        exact (bounds query).trans ((lowerRead query).and (upperRead query))
      have before : lower < upper := by
        obtain ⟨query, queryMember⟩ := piece.nonempty
        rw [carrier] at queryMember
        exact queryMember.1.trans_le queryMember.2
      exact piece.isMaximal_of_times_eq_Ioc lower upper before carrier
        lowerJump upperJump (leftContinuous lower)
    · have carrier : piece.times = Ioi lower := by
        ext query
        rw [bounds query, lowerRead query]
        constructor
        · exact fun conditions ↦ conditions.1
        · intro condition
          exact ⟨condition, fun atom incidence ↦ False.elim (upperExists ⟨atom, incidence⟩)⟩
      exact piece.isMaximal_of_times_eq_Ioi lower carrier lowerJump (leftContinuous lower)
  · by_cases upperExists : ∃ atom, M.EdgeAtAtomOnSide atom .bottom oriented.lastEdge
    · obtain ⟨upperAtom, upperIncidence⟩ := upperExists
      let upper : ℝ≥0 := ⟨state.2 upperAtom, (htimes upperAtom).1⟩
      have upperJump : VelocityDiscontinuousAt gamma piece.particle upper :=
        boundaryJump upperAtom .bottom oriented.lastEdge lastMember upperIncidence
          (maximal.atomKind_eq_C_of_bottom_incidence_lastEdge hpath upperIncidence)
      have upperRead (query : ℝ≥0) :
          (∀ atom, M.EdgeAtAtomOnSide atom .bottom oriented.lastEdge →
            (query : ℝ) ≤ state.2 atom) ↔ query ≤ upper := by
        constructor
        · intro conditions
          exact conditions upperAtom upperIncidence
        · intro condition atom incidence
          change (query : ℝ) ≤ state.2 upperAtom at condition
          have equal := hpath.eq_atom_of_edgeAtAtomOnSide incidence upperIncidence
          simpa only [equal] using condition
      have carrier : piece.times = Iic upper := by
        ext query
        rw [bounds query, upperRead query]
        constructor
        · exact fun conditions ↦ conditions.2
        · intro condition
          exact ⟨fun atom incidence ↦ False.elim (lowerExists ⟨atom, incidence⟩), condition⟩
      exact piece.isMaximal_of_times_eq_Iic upper carrier upperJump
    · have carrier : piece.times = univ := by
        ext query
        rw [bounds query]
        constructor
        · exact fun _ ↦ mem_univ query
        · intro _
          exact ⟨fun atom incidence ↦ False.elim (lowerExists ⟨atom, incidence⟩),
            fun atom incidence ↦ False.elim (upperExists ⟨atom, incidence⟩)⟩
      rw [piece.isMaximal_iff]
      intro larger _
      rw [carrier]
      exact subset_univ larger.times

/-- The actual original segment-cell piece is genuinely globally maximal.
Its particle and carrier equations are the proved constructor readers,
and its boundary C-collisions are derived from original segment maximality. -/
theorem isMaximal_definition73AssembledOvSegmentLinearPiece
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) (horizon : ℝ≥0)
    (htimes : ∀ atom, 0 ≤ state.2 atom ∧ state.2 atom ≤ (horizon : ℝ))
    (segment : M.MaximalOvSegment) (edge : M.Edge) (member : edge ∈ segment.1) :
    (hpath.definition73AssembledOvSegmentLinearPiece labels presentations epsilon
      state hregular horder horizon htimes segment edge member).IsMaximal := by
  have actual := hpath.definition73AssembledOvSegmentLinearPiece_spec labels presentations
    epsilon state hregular horder horizon htimes segment edge member
  exact isMaximal_of_actual_ovSegment_cell hpath labels presentations hepsilon state
    hregular horder hinjective horizon htimes segment edge member
    (hpath.definition73AssembledOvSegmentLinearPiece labels presentations epsilon
      state hregular horder horizon htimes segment edge member) actual.1 actual.2.1

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
