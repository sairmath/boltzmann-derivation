module

public import Boltzmann.Molecule.LinePath
public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.Clusters

/-!
# The one-line, atom-free incidence carrier

A single particle line consisting of one empty end, with no atoms, no ports
and no initial links.  It is the smallest carrier exhibiting an atom-free
line, and the intended summand for adjoining such a line to an existing
molecule through the disjoint union.

Layer data is chosen with the start above the finish, so the line occurs in no
layer at all whenever the layer interval has more than one point.  Ordered
lifespans permit this precisely because the line carries no atom.

This module builds the carrier, the layer data, the molecule and its
well-formedness.  It does not build a labeled molecule, does not form any
coproduct, and makes no claim about Definition-3.20 representatives.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

/-- One particle line carrying a single empty end and nothing else. -/
def emptyLineIncidence : RawIncidence where
  atomCount := 0
  edgeCount := 1
  portCount := 0
  lineCount := 1
  linkCount := 0
  atomKind atom := (Identity.equivFin atom).elim0
  edgeForm _ := .emptyEnd
  portEdge port := (Identity.equivFin port).elim0
  portAtom port := (Identity.equivFin port).elim0
  portSide port := (Identity.equivFin port).elim0
  lineOfEdge _ := Identity.equivFin.symm 0

@[simp] theorem emptyLineIncidence_edgeForm (edge : emptyLineIncidence.Edge) :
    emptyLineIncidence.edgeForm edge = .emptyEnd := rfl

theorem emptyLineIncidence_port_isEmpty : IsEmpty emptyLineIncidence.Port :=
  ⟨fun port => (Identity.equivFin port).elim0⟩

theorem emptyLineIncidence_atom_isEmpty : IsEmpty emptyLineIncidence.Atom :=
  ⟨fun atom => (Identity.equivFin atom).elim0⟩

theorem emptyLineIncidence_edge_subsingleton
    (first second : emptyLineIncidence.Edge) : first = second := by
  have := Identity.equivFin (kind := .edge) (count := 1)
  exact this.injective (Subsingleton.elim _ _)

theorem emptyLineIncidence_line_subsingleton
    (first second : emptyLineIncidence.Line) : first = second := by
  have := Identity.equivFin (kind := .line) (count := 1)
  exact this.injective (Subsingleton.elim _ _)

@[simp] theorem emptyLineIncidence_portsOfEdge (edge : emptyLineIncidence.Edge) :
    emptyLineIncidence.portsOfEdge edge = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem ?_
  intro port _
  exact emptyLineIncidence_port_isEmpty.false port

/-- The empty end is a bottom end and a top end of its line. -/
theorem emptyLineIncidence_mem_endEdgesOnSide (side : Side)
    (edge : emptyLineIncidence.Edge) :
    edge ∈ emptyLineIncidence.endEdgesOnSide side := by
  classical
  simp [endEdgesOnSide]

theorem emptyLineIncidence_lineEndWellFormed :
    emptyLineIncidence.LineEndWellFormed where
  bottomEnd_card line := by
    classical
    refine Finset.card_eq_one.mpr ⟨Identity.equivFin.symm ⟨0, Nat.zero_lt_one⟩, ?_⟩
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · simp only [bottomEndsOfLine, Finset.mem_filter]
      exact ⟨emptyLineIncidence_mem_endEdgesOnSide .bottom _,
        emptyLineIncidence_line_subsingleton _ _⟩
    · intro other _
      exact emptyLineIncidence_edge_subsingleton _ _
  topEnd_card line := by
    classical
    refine Finset.card_eq_one.mpr ⟨Identity.equivFin.symm ⟨0, Nat.zero_lt_one⟩, ?_⟩
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · simp only [topEndsOfLine, Finset.mem_filter]
      exact ⟨emptyLineIncidence_mem_endEdgesOnSide .top _,
        emptyLineIncidence_line_subsingleton _ _⟩
    · intro other _
      exact emptyLineIncidence_edge_subsingleton _ _

theorem emptyLineIncidence_linePathWellFormed :
    emptyLineIncidence.LinePathWellFormed where
  bondOrientation :=
    { bottomPort_card := by
        intro edge hbond
        exact absurd hbond (by simp)
      topPort_card := by
        intro edge hbond
        exact absurd hbond (by simp) }
  nonemptyEndArity := by
    intro edge status hform
    exact absurd hform (by simp)
  emptyEndArity := by
    intro edge _
    simp
  lineEnds := emptyLineIncidence_lineEndWellFormed
  formsPath line := by
    classical
    refine Or.inl ⟨rfl, ?_⟩
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · simp only [mem_edgesOfLine]
      exact emptyLineIncidence_line_subsingleton _ _
    · intro other _
      exact emptyLineIncidence_edge_subsingleton _ _

end RawIncidence

/-! ## No retained collisions, and hence no `C`-skeleton bond -/

namespace RawIncidence

theorem emptyLineIncidence_cAtom_isEmpty : IsEmpty emptyLineIncidence.CAtom :=
  ⟨fun atom => (Identity.equivFin atom.1).elim0⟩

@[simp] theorem emptyLineIncidence_cAtomsAtEdgeSide
    (edge : emptyLineIncidence.Edge) (side : Side) :
    emptyLineIncidence.cAtomsAtEdgeSide edge side = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem ?_
  intro atom _
  exact emptyLineIncidence_cAtom_isEmpty.false atom

/-- Every deleted-skeleton edge of the atom-free carrier has no retained
endpoint slot at all. -/
theorem emptyLineIncidence_cSkeletonEndpointSlotNumber
    (edge : emptyLineIncidence.CSkeletonEdge) :
    emptyLineIncidence.cSkeletonEndpointSlotNumber
      emptyLineIncidence_linePathWellFormed edge = 0 := by
  simp [cSkeletonEndpointSlotNumber]

/-- **The atom-free carrier has no `C`-skeleton bond.**

A bond needs two retained endpoint slots, and this carrier has no retained
collision to fill either. -/
theorem emptyLineIncidence_cSkeletonBond_isEmpty :
    IsEmpty (emptyLineIncidence.CSkeletonBond
      emptyLineIncidence_linePathWellFormed) := by
  constructor
  intro bond
  have hslots :=
    (emptyLineIncidence.cSkeletonEdgeForm_eq_bond_iff
      emptyLineIncidence_linePathWellFormed bond.1).mp bond.2
  rw [emptyLineIncidence_cSkeletonEndpointSlotNumber] at hslots
  exact absurd hslots (by decide)

end RawIncidence

/-! ## Layer data with a reversed lifespan -/

open RawIncidence

/-- Layer data putting the single line's start above its finish.

The line therefore occurs in no layer at all, provided the layer interval has
more than one point.  Ordered lifespans do not forbid this, because the line
carries no atom. -/
def emptyLineLayers (bounds : LayerBounds) : LayerData emptyLineIncidence where
  bounds := bounds
  atomLayer atom := (Identity.equivFin atom).elim0
  startLayer _ := bounds.top
  finishLayer _ := .physical bounds.bottom

@[simp] theorem emptyLineLayers_bounds (bounds : LayerBounds) :
    (emptyLineLayers bounds).bounds = bounds := rfl

theorem emptyLineLayers_wellFormed (bounds : LayerBounds) :
    (emptyLineLayers bounds).WellFormed where
  parentLayersMonotone := by
    intro parent _ _
    exact (Identity.equivFin parent).elim0
  atomsWithinLifespans := by
    intro atom _ _
    exact (Identity.equivFin atom).elim0

/-- **The single line occurs in no layer**, as soon as the layer interval has
more than one point. -/
theorem emptyLineLayers_not_lineOccursAt (bounds : LayerBounds)
    (hlt : bounds.ellLo < bounds.ellHi) (line : emptyLineIncidence.Line)
    (layer : AtomLayer bounds) :
    ¬ (emptyLineLayers bounds).LineOccursAt line layer := by
  intro hoccurs
  rw [(emptyLineLayers bounds).lineOccursAt_iff_endpointIndex] at hoccurs
  have hstart : ((emptyLineLayers bounds).startLayer line).1 = bounds.ellHi :=
    rfl
  have hfinish :
      ((emptyLineLayers bounds).finishLayer line).endpointIndex =
        bounds.ellLo := rfl
  rw [hstart, hfinish] at hoccurs
  omega

/-- The single line is not a root line: its finish is a physical layer. -/
theorem emptyLineLayers_not_isRootLine (bounds : LayerBounds)
    (line : emptyLineIncidence.Line) :
    ¬ (emptyLineLayers bounds).IsRootLine line := by
  intro hroot
  have hphysical :
      (FinishLayer.physical bounds.bottom : FinishLayer bounds) =
        .rootSentinel := hroot
  exact absurd hphysical (by simp)

/-! ## The molecule -/

/-- The one-line atom-free molecule over a chosen layer interval. -/
def emptyLineData (bounds : LayerBounds) : MoleculeData where
  incidence := emptyLineIncidence
  layers := emptyLineLayers bounds
  links := ⟨fun link => (Identity.equivFin link).elim0⟩

@[simp] theorem emptyLineData_incidence (bounds : LayerBounds) :
    (emptyLineData bounds).incidence = emptyLineIncidence := rfl

@[simp] theorem emptyLineData_layers_bounds (bounds : LayerBounds) :
    (emptyLineData bounds).layers.bounds = bounds := rfl

theorem emptyLineData_wellFormed (bounds : LayerBounds) :
    (emptyLineData bounds).WellFormed where
  linePathWellFormed := emptyLineIncidence_linePathWellFormed
  atomsHaveTwoTopPorts := by
    intro atom
    exact (Identity.equivFin atom).elim0
  atomsHaveTwoBottomPorts := by
    intro atom
    exact (Identity.equivFin atom).elim0
  parentAcyclic := by
    intro atom _
    exact (Identity.equivFin atom).elim0
  layerWellFormed := emptyLineLayers_wellFormed bounds
  initialLinkWellFormed :=
    { linkEnds_injective := by
        intro link _ _
        exact (Identity.equivFin link).elim0
      ellLo_eq_one := by
        intro link
        exact (Identity.equivFin link).elim0
      endpoints_start_at_one := by
        intro link
        exact (Identity.equivFin link).elim0 }

/-! ## The summand contributes no layer structure

The single line never crosses a layer, since it does not even occur in one.

Definition 3.20's layer components and layer clusters are quotients of the
atoms of a layer, so this molecule has none of either.  That is not stated
here, because those carriers live in a module this one does not import.
-/

/-- The single line never crosses a layer. -/
theorem emptyLineLayers_linesCrossingAt_eq_empty (bounds : LayerBounds)
    (hlt : bounds.ellLo < bounds.ellHi) (layer : AtomLayer bounds) :
    (emptyLineLayers bounds).linesCrossingAt layer = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem ?_
  intro line hline
  simp only [LayerData.linesCrossingAt, Finset.mem_filter] at hline
  rw [(emptyLineLayers bounds).lineCrossesAt_iff_endpointIndex] at hline
  have hstart : ((emptyLineLayers bounds).startLayer line).1 = bounds.ellHi :=
    rfl
  have hfinish :
      ((emptyLineLayers bounds).finishLayer line).endpointIndex =
        bounds.ellLo := rfl
  rw [hstart, hfinish] at hline
  omega

/-- The single line never occurs in a layer, so no layer of the summand has
any occurring line. -/
theorem emptyLineLayers_linesOccurringAt_eq_empty (bounds : LayerBounds)
    (hlt : bounds.ellLo < bounds.ellHi) (layer : AtomLayer bounds) :
    (emptyLineLayers bounds).linesOccurringAt layer = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem ?_
  intro line hline
  simp only [LayerData.linesOccurringAt, Finset.mem_filter] at hline
  exact emptyLineLayers_not_lineOccursAt bounds hlt line layer hline.2

end Boltzmann.Molecule
