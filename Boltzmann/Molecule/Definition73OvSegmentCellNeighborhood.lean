module

public import Boltzmann.Molecule.Definition73OvSegmentTimeCellConnected
public import Boltzmann.Molecule.MaximalOvSegmentCollisionBoundaries
public import Boltzmann.Molecule.Definition73AssembledCollisionIncidence

/-!
# Actual ov-segment cells are neighborhoods away from velocity jumps

Locked source: arXiv:2408.07818v3, Definition 3.1(4), Definitions
3.7--3.8 and Remark 7.4(1), printed pages 26--28 and 64--65.
The original maximal ov-segment's cell is a genuine neighborhood of any
of its points where its actual assembled particle has no velocity jump.

The existing ordered-segment equivalence gives the exact outer bounds.
Its lower bounds are already strict. Any upper boundary atom is C by
original path maximality, and its boundary edge belongs to the same
original particle line. Actual collision incidence therefore excludes
equality at that upper bound. The resulting finite family of strict
inequalities defines an open neighborhood inside the original cell.

No horizon or nonnegativity assumption on all atom times is necessary:
only a candidate upper boundary needs to be nonnegative, and cell
membership derives that fact from the nonnegative query. The topology is
the original relative topology on the nonnegative time axis, including
zero. Complete regularity, positive diameter, strict parent order and
explicit time injectivity remain; no all-C, interior, affine-neighborhood,
physical indicator or prescribed-dynamics assumption is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- An actual segment cell is a neighborhood at each of its non-jump
points. Upper-endpoint exclusion follows from the genuine assembled
collision, rather than an assumed interior condition or endpoint deletion. -/
theorem definition73OvSegmentTimeCell_mem_nhds_of_not_velocityDiscontinuousAt
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2)
    (segment : M.MaximalOvSegment) (edge : M.Edge) (member : edge ∈ segment.1)
    (query : ℝ≥0) (hcell : query ∈ definition73OvSegmentTimeCell state.2 segment)
    (hnojump : ¬ VelocityDiscontinuousAt
      (hpath.definition73AssembledTrajectory labels state.1 state.2)
      (labels (M.lineOfEdge edge)) query) :
    definition73OvSegmentTimeCell state.2 segment ∈ 𝓝 query := by
  let oriented := ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv hpath).symm segment).1
  have maximal : oriented.IsMaximal :=
    ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv hpath).symm segment).2
  have bridge : oriented.edges.toFinset = segment.1 :=
    RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv_symm_toFinset hpath segment
  have lastMember : oriented.lastEdge ∈ segment.1 := by
    rw [← bridge]
    exact List.mem_toFinset.mpr oriented.lastEdge_mem
  have owner : M.lineOfEdge oriented.lastEdge = M.lineOfEdge edge :=
    M.lineOfEdge_eq_of_sameMaximalOvSegment
      (M.sameMaximalOvSegment_of_mem_maximalOvSegment segment lastMember member)
  have bounds (near : ℝ≥0) :
      near ∈ definition73OvSegmentTimeCell state.2 segment ↔
        (∀ atom, M.EdgeAtAtomOnSide atom .top oriented.firstEdge →
          state.2 atom < (near : ℝ)) ∧
        (∀ atom, M.EdgeAtAtomOnSide atom .bottom oriented.lastEdge →
          (near : ℝ) ≤ state.2 atom) :=
    hpath.mem_definition73OvSegmentTimeCell_iff_outerIncidences
      state.2 horder segment near
  have atQuery := (bounds query).mp hcell
  have strictUpper : ∀ atom, M.EdgeAtAtomOnSide atom .bottom oriented.lastEdge →
      (query : ℝ) < state.2 atom := by
    intro atom incidence
    have weak := atQuery.2 atom incidence
    rcases lt_or_eq_of_le weak with strict | equal
    · exact strict
    · have hzero : 0 ≤ state.2 atom := query.2.trans weak
      have kind : M.atomKind atom = .C :=
        maximal.atomKind_eq_C_of_bottom_incidence_lastEdge hpath incidence
      have participation :=
        (hpath.particleParticipates_definition73AssembledTrajectory_iff_incidence
          labels hepsilon state hinjective horder (presentations atom) kind
          (hregular atom) hzero (M.lineOfEdge edge) .bottom).mpr
            ⟨oriented.lastEdge, incidence, owner⟩
      obtain ⟨other, normal, collision⟩ := participation
      have timeEq : (⟨state.2 atom, hzero⟩ : ℝ≥0) = query :=
        Subtype.ext equal.symm
      exact (hnojump (by simpa only [timeEq] using collision.discontinuities.first)).elim
  let neighborhood : Set ℝ≥0 := {near |
    (∀ atom, M.EdgeAtAtomOnSide atom .top oriented.firstEdge →
      state.2 atom < (near : ℝ)) ∧
    (∀ atom, M.EdgeAtAtomOnSide atom .bottom oriented.lastEdge →
      (near : ℝ) < state.2 atom)}
  have openNeighborhood : IsOpen neighborhood := by
    dsimp only [neighborhood]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_iInter_of_finite fun atom ↦
      isOpen_iInter_of_finite fun _ ↦ ?_).inter ?_
    · exact isOpen_lt continuous_const NNReal.continuous_coe
    · refine isOpen_iInter_of_finite fun atom ↦
        isOpen_iInter_of_finite fun _ ↦ ?_
      exact isOpen_lt NNReal.continuous_coe continuous_const
  have memberNeighborhood : query ∈ neighborhood := ⟨atQuery.1, strictUpper⟩
  apply Filter.mem_of_superset (openNeighborhood.mem_nhds memberNeighborhood)
  intro near nearby
  exact (bounds near).mpr ⟨nearby.1, fun atom incidence ↦ (nearby.2 atom incidence).le⟩

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
