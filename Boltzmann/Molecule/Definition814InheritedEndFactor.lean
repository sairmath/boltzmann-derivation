module

public import Boltzmann.Molecule.Definition814SingletonFirstAnchor
public import Boltzmann.Molecule.Definition814OverlapFactorCompatibility
public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment
public import Boltzmann.Molecule.Cutting.CutEffect

/-!
# The inherited bottom-end factor at the singleton-first anchor

Locked source: Definition 8.12(3) and Proposition 8.14, printed pages 72--73.
When the first original edge is not a bond but the segment has a bond, the
first actual atom is O. The inherited edge and the actual incoming-bond
anchor are its literal bottom/top serial pair. In a regular molecule the
inherited edge is free, derived from the second atom supplied by that bond.

The inherited endpoint is NOT a coordinate of the bond-only chain. Its
original local O-vector factor is retained explicitly below, on the
original ordered two-phase carrier. The proof identifies the actual branch
in any Definition 7.3 presentation and integrates that original kernel,
including the other branch factor. Nothing here applies to the C-endpoint
case or proves the full general-cut carrier or singular-operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}

private theorem inheritedEnd_bond_of_opposite_incidence
    (hpath : M.LinePathWellFormed) {edge : M.Edge} {bottom top : M.Atom}
    (bottomIncidence : M.EdgeAtAtomOnSide bottom .bottom edge)
    (topIncidence : M.EdgeAtAtomOnSide top .top edge) : M.edgeForm edge = .bond := by
  classical
  rcases (M.edgeAtAtomOnSide_iff bottom .bottom edge).mp bottomIncidence with
    ⟨bottomPort, _, bottomSide, bottomEdge⟩
  rcases (M.edgeAtAtomOnSide_iff top .top edge).mp topIncidence with
    ⟨topPort, _, topSide, topEdge⟩
  have bottomMember : bottomPort ∈ M.portsOfEdge edge :=
    (M.mem_portsOfEdge edge bottomPort).mpr bottomEdge
  have topMember : topPort ∈ M.portsOfEdge edge :=
    (M.mem_portsOfEdge edge topPort).mpr topEdge
  cases form : M.edgeForm edge with
  | bond => rfl
  | nonemptyEnd status =>
      have arity := hpath.nonemptyEndArity edge status form
      have same := (Finset.card_eq_one_iff_existsUnique.mp arity).unique bottomMember topMember
      subst topPort
      simp [bottomSide] at topSide
  | emptyEnd =>
      have empty := M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity form
      rw [empty] at bottomMember
      simp at bottomMember

/-- The inherited bottom edge and the already constructed genuine incoming
bond meet serially at the first actual atom, which is necessarily O. -/
theorem inheritedFirstAnchor_kind_and_serial
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest)
    (inherited : M.edgeForm segment.firstEdge ≠ .bond) :
    M.atomKind first = .O ∧ M.SerialAt first segment.firstEdge
      (singletonFirstIncomingBond hpath segment nonempty first rest order).val.val := by
  classical
  cases edgesOrder : segment.edges with
  | nil => exact False.elim (segment.nonempty edgesOrder)
  | cons lower tail =>
      have firstEdgeEq : segment.firstEdge = lower := by
        simp [firstEdge, edgesOrder]
      have notBond : M.edgeForm lower ≠ .bond := by
        simpa only [firstEdgeEq] using inherited
      cases tail with
      | nil =>
          obtain ⟨bond, member⟩ := nonempty
          have originalMember := (mem_bondsInSegment segment bond).mp member
          have same : bond.val = lower := by
            simpa only [edgesOrder, List.mem_singleton] using originalMember
          exact False.elim (notBond (same ▸ bond.property))
      | cons upper remaining =>
          have step : M.OSerialNext lower upper := by
            exact (List.isChain_cons_cons.mp
              (show (lower :: upper :: remaining).IsChain M.OSerialNext by
                simpa only [edgesOrder] using segment.chain)).1
          have serial := M.serialAt_oSerialAtom step
          have firstEq : first = M.oSerialAtom step := by
            rcases first_atom_incidence_cases hpath segment first rest order with
              top | ⟨_, bottom⟩
            · have top' : M.EdgeAtAtomOnSide first .top lower := by
                simpa only [firstEdgeEq] using top
              exact False.elim (notBond
                (inheritedEnd_bond_of_opposite_incidence hpath serial.1 top'))
            · have bottom' : M.EdgeAtAtomOnSide first .bottom lower := by
                simpa only [firstEdgeEq] using bottom
              exact hpath.eq_atom_of_edgeAtAtomOnSide bottom' serial.1
          have bottom : M.EdgeAtAtomOnSide first .bottom segment.firstEdge := by
            rw [firstEq, firstEdgeEq]
            exact serial.1
          let bond := singletonFirstIncomingBond hpath segment nonempty first rest order
          have child : hpath.bondOrientation.childAtom bond.val = first :=
            singletonFirstIncomingBond_child hpath segment nonempty first rest order
          have top : M.EdgeAtAtomOnSide first .top bond.val.val := by
            rw [← child]
            exact (hpath.bondOrientation.parentVia_endpoints bond.val).2.2
          have kind : M.atomKind first = .O := by
            rw [firstEq]
            exact M.oSerialAtom_kind step
          refine ⟨kind, bottom, top, ?_⟩
          exact (segment.lineOfEdge_eq_firstEdge_of_mem
            ((mem_bondsInSegment segment bond.val).mp bond.property)).symm

/-- The exact original bottom port pairs with the exact original top port
already proved free by the singleton cut, without relabeling either edge. -/
theorem inheritedFirstAnchor_exists_bottomPort
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest)
    (inherited : M.edgeForm segment.firstEdge ≠ .bond) :
    ∃ bottom : M.Port, M.portAtom bottom = first ∧ M.portSide bottom = .bottom ∧
      M.portEdge bottom = segment.firstEdge ∧
      M.Definition73SerialPairAt first bottom
        (singletonFirstAnchorPort hpath segment nonempty first rest order) := by
  have serial := (inheritedFirstAnchor_kind_and_serial
    hpath segment nonempty first rest order inherited).2
  obtain ⟨bottom, atomEq, sideEq, edgeEq⟩ :=
    (M.edgeAtAtomOnSide_iff first .bottom segment.firstEdge).mp serial.1
  refine ⟨bottom, atomEq, sideEq, edgeEq,
    (M.mem_bottomPortsAt first bottom).mpr ⟨atomEq, sideEq⟩,
    (M.mem_topPortsAt first _).mpr
      ⟨singletonFirstAnchorPort_atom hpath segment nonempty first rest order,
        singletonFirstAnchorPort_side hpath segment nonempty first rest order⟩, ?_⟩
  rw [edgeEq, singletonFirstAnchorPort_edge]
  exact serial.2.2

/-- Under original regularity this inherited end is genuinely free. The
two distinct segment atoms are derived from the actual incoming bond. -/
theorem inheritedFirstAnchor_firstEdge_free
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest)
    (inherited : M.edgeForm segment.firstEdge ≠ .bond) :
    M.edgeForm segment.firstEdge = .nonemptyEnd .free := by
  classical
  let bond := singletonFirstIncomingBond hpath segment nonempty first rest order
  obtain ⟨bottom, atomEq, _, edgeEq, _⟩ := inheritedFirstAnchor_exists_bottomPort
    hpath segment nonempty first rest order inherited
  have firstMember : first ∈ M.segmentAtoms segment.firstEdge := by
    rw [← atomEq, ← edgeEq]
    exact M.portAtom_mem_segmentAtoms bottom
  have parentMember := parentAtomOnSegment_mem_segmentAtoms hpath segment bond
  have distinct : hpath.bondOrientation.parentAtom bond.val ≠ first := by
    intro same
    have member : hpath.bondOrientation.parentAtom bond.val ∈ parentAtoms hpath segment :=
      (mem_parentAtoms hpath segment _).mpr ⟨bond.val, bond.property, rfl⟩
    rw [same] at member
    exact first_atom_not_mem_parentAtoms hpath segment first rest order member
  have notFixed := M.edgeForm_ne_fixed_of_two_atoms hpath hreg
    parentMember firstMember distinct (M.sameMaximalOvSegment_refl segment.firstEdge)
  cases form : M.edgeForm segment.firstEdge with
  | bond => exact False.elim (inherited form)
  | emptyEnd =>
      have bottomIncidence := (inheritedFirstAnchor_kind_and_serial
        hpath segment nonempty first rest order inherited).2.1
      exact False.elim
        (hpath.not_edgeAtAtomOnSide_of_emptyEnd form first .bottom bottomIncidence)
  | nonemptyEnd status =>
      cases status with
      | fixed => exact False.elim (notFixed form)
      | free => rfl

private theorem inheritedEnd_serialAt_of_presentation_pair
    {atom : M.Atom} {lower upper : M.Port}
    (serial : M.Definition73SerialPairAt atom lower upper) :
    M.SerialAt atom (M.portEdge lower) (M.portEdge upper) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge serial.1, ?_, serial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨upper, ((M.mem_topPortsAt atom upper).mp serial.2.1).1,
    ((M.mem_topPortsAt atom upper).mp serial.2.1).2, rfl⟩

/-- Any actual branch presentation locates both original edge identities
in one and the same branch, not merely on the same support. -/
theorem inheritedFirstAnchor_presentation_edges
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest)
    (inherited : M.edgeForm segment.firstEdge ≠ .bond)
    (presentation : M.Definition73AtomBranchPresentation first) :
    (segment.firstEdge = M.portEdge presentation.bottomFirst ∧
      (singletonFirstIncomingBond hpath segment nonempty first rest order).val.val =
        M.portEdge presentation.topFirst) ∨
    (segment.firstEdge = M.portEdge presentation.bottomSecond ∧
      (singletonFirstIncomingBond hpath segment nonempty first rest order).val.val =
        M.portEdge presentation.topSecond) := by
  have serial := (inheritedFirstAnchor_kind_and_serial
    hpath segment nonempty first rest order inherited).2
  obtain ⟨bottom, atomEq, sideEq, edgeEq⟩ :=
    (M.edgeAtAtomOnSide_iff first .bottom segment.firstEdge).mp serial.1
  have member := (M.mem_bottomPortsAt first bottom).mpr ⟨atomEq, sideEq⟩
  rcases presentation.bottom_exhaustive bottom member with branch | branch
  · have lowerEq : segment.firstEdge = M.portEdge presentation.bottomFirst := by
      rw [← edgeEq, branch]
    exact Or.inl (M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge segment.firstEdge) rfl (by rw [lowerEq]) serial
      (inheritedEnd_serialAt_of_presentation_pair presentation.first_serial))
  · have lowerEq : segment.firstEdge = M.portEdge presentation.bottomSecond := by
      rw [← edgeEq, branch]
    exact Or.inr (M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge segment.firstEdge) rfl (by rw [lowerEq]) serial
      (inheritedEnd_serialAt_of_presentation_pair presentation.second_serial))

/-- The original ordered O-vector kernel retains the inherited-end Dirac
on its actual branch and the other original branch factor, with unit mass.
The alternatives preserve the original pair order; they do not silently
swap either coordinate or replace the full kernel by one branch. -/
theorem inheritedFirstAnchor_original_vector_factors
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest)
    (inherited : M.edgeForm segment.firstEdge ≠ .bond)
    (presentation : M.Definition73AtomBranchPresentation first)
    {d : ℕ} (phases : Definition73AllEdgePhaseConfiguration d M) (time epsilon : ℝ) :
    ((singletonFirstIncomingBond hpath segment nonempty first rest order).val.val =
        M.portEdge presentation.topFirst ∧
      definition73VectorDiracKernel (M.atomKind first) epsilon
        (time, presentation.incomingPhasePair phases) =
          (definition814SerialResidualDirac (phases segment.firstEdge)).prod
            (definition814SerialResidualDirac (phases (M.portEdge presentation.bottomSecond)))) ∨
    ((singletonFirstIncomingBond hpath segment nonempty first rest order).val.val =
        M.portEdge presentation.topSecond ∧
      definition73VectorDiracKernel (M.atomKind first) epsilon
        (time, presentation.incomingPhasePair phases) =
          (definition814SerialResidualDirac (phases (M.portEdge presentation.bottomFirst))).prod
            (definition814SerialResidualDirac (phases segment.firstEdge))) := by
  have kind := (inheritedFirstAnchor_kind_and_serial
    hpath segment nonempty first rest order inherited).1
  have kernel := definition73VectorDiracKernel_overlap_eq_serialResidual_product
    epsilon (time, presentation.incomingPhasePair phases)
  rcases inheritedFirstAnchor_presentation_edges
    hpath segment nonempty first rest order inherited presentation with branch | branch
  · refine Or.inl ⟨branch.2, ?_⟩
    simpa only [kind, RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
      ← branch.1] using kernel
  · refine Or.inr ⟨branch.2, ?_⟩
    simpa only [kind, RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
      ← branch.1] using kernel

/-- Exact evaluation of the original local vector factor, with both branch
coordinates and arbitrary remaining nonnegative test retained. In its
first branch, the incoming-bond anchor equals the inherited bottom phase;
in its second branch the analogous equality occupies the second coordinate.
No bond-chain diagonal is used to supply this missing endpoint factor. -/
theorem inheritedFirstAnchor_original_vector_lintegral
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
    (order : segment.atomsLowToHigh = first :: rest)
    (inherited : M.edgeForm segment.firstEdge ≠ .bond)
    (presentation : M.Definition73AtomBranchPresentation first)
    {d : ℕ} (phases : Definition73AllEdgePhaseConfiguration d M) (time epsilon : ℝ)
    (Q : PhasePoint d × PhasePoint d → ℝ≥0∞) :
    ((singletonFirstIncomingBond hpath segment nonempty first rest order).val.val =
        M.portEdge presentation.topFirst ∧
      (∫⁻ outgoing, Q outgoing ∂definition73VectorDiracKernel (M.atomKind first) epsilon
        (time, presentation.incomingPhasePair phases)) =
          Q (phases segment.firstEdge, phases (M.portEdge presentation.bottomSecond))) ∨
    ((singletonFirstIncomingBond hpath segment nonempty first rest order).val.val =
        M.portEdge presentation.topSecond ∧
      (∫⁻ outgoing, Q outgoing ∂definition73VectorDiracKernel (M.atomKind first) epsilon
        (time, presentation.incomingPhasePair phases)) =
          Q (phases (M.portEdge presentation.bottomFirst), phases segment.firstEdge)) := by
  have kind := (inheritedFirstAnchor_kind_and_serial
    hpath segment nonempty first rest order inherited).1
  have integral := lintegral_definition73VectorDiracKernel_overlap_serialResidual
    epsilon (time, presentation.incomingPhasePair phases) Q
  simp_rw [lintegral_definition814SerialResidualDirac] at integral
  rcases inheritedFirstAnchor_presentation_edges
    hpath segment nonempty first rest order inherited presentation with branch | branch
  · refine Or.inl ⟨branch.2, ?_⟩
    simpa only [kind, RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
      ← branch.1] using integral
  · refine Or.inr ⟨branch.2, ?_⟩
    simpa only [kind, RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
      ← branch.1] using integral

end
end Boltzmann.Molecule.RawIncidence.OvSegment
