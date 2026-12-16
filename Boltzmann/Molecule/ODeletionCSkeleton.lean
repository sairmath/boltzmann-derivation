module

public import Boltzmann.Molecule.OCreationDeletedClusters

/-!
# The deleted C-skeleton under one O-deletion

A certified Definition-3.10 O-deletion preserves the C-atoms and the
maximal ov-segments that become edges after all O-atoms are deleted.  This
file constructs the corresponding carrier equivalences and proves exact
side-resolved endpoint incidence.  The statements include singleton
maximal segments representing atom-free particle lines.

The endpoint theorem is phrased using incidence with any raw edge in the
maximal segment.  A separate boundary lemma proves that, for a C-atom, this
is exactly membership in the two boundary slots of the oriented C-skeleton
edge.  This formulation is insensitive to how many raw O-edges are collapsed
by the deletion while retaining the two slots of loops.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

noncomputable section

/-- Two raw edges belonging to one represented maximal ov-segment are
O-serially connected. -/
theorem sameMaximalOvSegment_of_mem_maximalOvSegment
    (M : RawIncidence) (segment : M.MaximalOvSegment)
    {first second : M.Edge} (hfirst : first ∈ segment.1)
    (hsecond : second ∈ segment.1) :
    M.SameMaximalOvSegment first second := by
  rcases (M.mem_maximalOvSegments segment.1).mp segment.2 with
    ⟨generator, hsegment⟩
  have hgeneratorFirst : M.SameMaximalOvSegment generator first := by
    rw [← M.mem_maximalOvSegmentEdges, hsegment]
    exact hfirst
  have hgeneratorSecond : M.SameMaximalOvSegment generator second := by
    rw [← M.mem_maximalOvSegmentEdges, hsegment]
    exact hsecond
  exact M.sameMaximalOvSegment_trans
    (M.sameMaximalOvSegment_symm hgeneratorFirst) hgeneratorSecond

/-- A represented maximal segment is the canonical owner of any raw edge
that it contains. -/
theorem eq_maximalOvSegmentOf_of_mem (M : RawIncidence)
    (segment : M.MaximalOvSegment) {edge : M.Edge}
    (hedge : edge ∈ segment.1) :
    segment = M.maximalOvSegmentOf edge := by
  exact (M.existsUnique_maximalOvSegment edge).unique hedge
    (M.mem_maximalOvSegmentOf edge)

/-- A C-skeleton edge is incident to an atom on a specified side when one
of the raw edges in its maximal ov-segment has that incidence. -/
def CSkeletonEdgeIncidentAtOnSide (M : RawIncidence)
    (segment : M.CSkeletonEdge) (atom : M.Atom) (side : Side) : Prop :=
  ∃ edge ∈ segment.1, M.EdgeAtAtomOnSide atom side edge

/-- Unoriented incidence of a C-skeleton edge with an atom. -/
def CSkeletonEdgeIncidentAt (M : RawIncidence)
    (segment : M.CSkeletonEdge) (atom : M.Atom) : Prop :=
  ∃ side : Side, M.CSkeletonEdgeIncidentAtOnSide segment atom side

namespace OvSegment

/-- A C-atom incident on the top side of an edge in an oriented ov-segment
can occur only at the first edge.  Every internal top incidence belongs to
the O-atom witnessing the preceding serial transition. -/
theorem eq_firstEdge_of_cAtom_top_incidence
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (atom : M.CAtom) {edge : M.Edge}
    (hedge : edge ∈ segment.edges)
    (hincidence : M.EdgeAtAtomOnSide atom.1 .top edge) :
    edge = segment.firstEdge := by
  rcases hlist : segment.edges with _ | ⟨first, rest⟩
  · exact False.elim (segment.nonempty hlist)
  · rw [show segment.firstEdge = first by
      simp [OvSegment.firstEdge, hlist]]
    rw [hlist] at hedge
    simp only [List.mem_cons] at hedge
    rcases hedge with rfl | hedge
    · rfl
    · cases hrest : rest with
      | nil => simp [hrest] at hedge
      | cons second tail =>
          have hchain : M.OSerialNext first second ∧
              (second :: tail).IsChain M.OSerialNext := by
            simpa [hlist, hrest] using segment.chain
          let suffix : M.OvSegment :=
            { edges := second :: tail
              nonempty := by simp
              nodup := by
                have hnodup : (first :: second :: tail).Nodup := by
                  simpa [hlist, hrest] using segment.nodup
                exact hnodup.tail
              chain := hchain.2 }
          have hedgeSuffix : edge ∈ suffix.edges := by
            simpa [suffix, hrest] using hedge
          have hedgeSecond := eq_firstEdge_of_cAtom_top_incidence
            hpath suffix atom hedgeSuffix hincidence
          have hedgeEq : edge = second := by
            simpa [suffix, OvSegment.firstEdge] using hedgeSecond
          rcases hchain.1 with ⟨transitionAtom, htransitionO, hserial⟩
          have hatom : atom.1 = transitionAtom :=
            hpath.eq_atom_of_edgeAtAtomOnSide hincidence
              (by simpa [hedgeEq] using hserial.2.1)
          have : M.atomKind atom.1 = .O := by
            rw [hatom]
            exact htransitionO
          rw [atom.2] at this
          cases this
termination_by segment.edges.length
decreasing_by simp [hlist, hrest]

/-- A C-atom incident on the bottom side of an edge in an oriented
ov-segment can occur only at the last edge.  Every internal bottom incidence
belongs to the O-atom witnessing the following serial transition. -/
theorem eq_lastEdge_of_cAtom_bottom_incidence
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (atom : M.CAtom) {edge : M.Edge}
    (hedge : edge ∈ segment.edges)
    (hincidence : M.EdgeAtAtomOnSide atom.1 .bottom edge) :
    edge = segment.lastEdge := by
  rcases hlist : segment.edges with _ | ⟨first, rest⟩
  · exact False.elim (segment.nonempty hlist)
  · cases hrest : rest with
    | nil =>
        rw [hlist, hrest] at hedge
        simpa [OvSegment.lastEdge, hlist, hrest] using hedge
    | cons second tail =>
        have hchain : M.OSerialNext first second ∧
            (second :: tail).IsChain M.OSerialNext := by
          simpa [hlist, hrest] using segment.chain
        rw [hlist] at hedge
        simp only [List.mem_cons] at hedge
        rcases hedge with rfl | hedge
        · rcases hchain.1 with ⟨transitionAtom, htransitionO, hserial⟩
          have hatom : atom.1 = transitionAtom :=
            hpath.eq_atom_of_edgeAtAtomOnSide hincidence hserial.1
          have : M.atomKind atom.1 = .O := by
            rw [hatom]
            exact htransitionO
          rw [atom.2] at this
          cases this
        · let suffix : M.OvSegment :=
            { edges := second :: tail
              nonempty := by simp
              nodup := by
                have hnodup : (first :: second :: tail).Nodup := by
                  simpa [hlist, hrest] using segment.nodup
                exact hnodup.tail
              chain := hchain.2 }
          have hedgeSuffix : edge ∈ suffix.edges := by
            simpa [suffix, hrest] using hedge
          have hedgeLast := eq_lastEdge_of_cAtom_bottom_incidence
            hpath suffix atom hedgeSuffix hincidence
          simpa [suffix, OvSegment.lastEdge, hlist, hrest] using hedgeLast
termination_by segment.edges.length
decreasing_by simp [hlist, hrest]

end OvSegment

/-- For a retained C-atom, incidence with any raw edge in a represented
maximal segment is exactly membership in the endpoint set of its oriented
C-skeleton edge. -/
theorem mem_cSkeletonEndpoints_iff_cSkeletonEdgeIncidentAt
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (segment : M.CSkeletonEdge) (atom : M.CAtom) :
    atom ∈ M.cSkeletonEndpoints hpath segment ↔
      M.CSkeletonEdgeIncidentAt segment atom.1 := by
  let oriented := M.orientedCSkeletonEdge hpath segment
  constructor
  · intro hmem
    rw [M.mem_cSkeletonEndpoints] at hmem
    rcases hmem with htop | hbottom
    · refine ⟨.top, oriented.firstEdge, ?_, htop⟩
      have : oriented.firstEdge ∈ oriented.edges.toFinset := by
        simpa using oriented.firstEdge_mem
      simpa [oriented, M.orientedCSkeletonEdge_toFinset hpath segment] using this
    · refine ⟨.bottom, oriented.lastEdge, ?_, hbottom⟩
      have : oriented.lastEdge ∈ oriented.edges.toFinset := by
        simpa using oriented.lastEdge_mem
      simpa [oriented, M.orientedCSkeletonEdge_toFinset hpath segment] using this
  · rintro ⟨side, edge, hedge, hincidence⟩
    have hedgeOriented : edge ∈ oriented.edges := by
      have : edge ∈ oriented.edges.toFinset := by
        simpa [oriented, M.orientedCSkeletonEdge_toFinset hpath segment]
          using hedge
      simpa using this
    rw [M.mem_cSkeletonEndpoints]
    cases side with
    | bottom =>
        right
        have hedgeLast := oriented.eq_lastEdge_of_cAtom_bottom_incidence
          hpath atom hedgeOriented hincidence
        simpa [hedgeLast] using hincidence
    | top =>
        left
        have hedgeFirst := oriented.eq_firstEdge_of_cAtom_top_incidence
          hpath atom hedgeOriented hincidence
        simpa [hedgeFirst] using hincidence

end

end RawIncidence

namespace ODeletion

noncomputable section

/-- A retained source C-atom cannot be the O-atom deleted at this step. -/
theorem cAtom_ne_site {source target : MoleculeData}
    (deletion : ODeletion source target) (atom : source.incidence.CAtom) :
    atom.1 ≠ deletion.site.atom := by
  intro hatom
  have hC := atom.2
  rw [hatom, deletion.site.isO] at hC
  cases hC

/-- Exact equivalence of C-atoms under one O-deletion. -/
def cAtomEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) :
    source.incidence.CAtom ≃ target.incidence.CAtom where
  toFun atom := ⟨deletion.atomEquiv ⟨atom.1, deletion.cAtom_ne_site atom⟩,
    (deletion.atomKind_map ⟨atom.1,
      deletion.cAtom_ne_site atom⟩).trans atom.2⟩
  invFun atom := ⟨(deletion.atomEquiv.symm atom.1).1, by
    calc
      source.incidence.atomKind (deletion.atomEquiv.symm atom.1).1 =
          target.incidence.atomKind
            (deletion.atomEquiv (deletion.atomEquiv.symm atom.1)) :=
        (deletion.atomKind_map (deletion.atomEquiv.symm atom.1)).symm
      _ = target.incidence.atomKind atom.1 := by simp
      _ = .C := atom.2⟩
  left_inv atom := by
    apply Subtype.ext
    change (deletion.atomEquiv.symm
      (deletion.atomEquiv ⟨atom.1, deletion.cAtom_ne_site atom⟩)).1 = atom.1
    rw [deletion.atomEquiv.symm_apply_apply]
  right_inv atom := by
    apply Subtype.ext
    exact deletion.atomEquiv.apply_symm_apply atom.1

/-- The represented target maximal segment containing the image of an
arbitrary representative of a source maximal segment. -/
def cSkeletonEdgeMap {source target : MoleculeData}
    (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge) :
    target.incidence.CSkeletonEdge :=
  target.incidence.maximalOvSegmentOf
    (deletion.edgeMap (Classical.choose segment.nonempty))

/-- The segment map sends the owner of every raw source edge to the owner of
its raw edge-map image. -/
theorem cSkeletonEdgeMap_eq_maximalOvSegmentOf_of_mem
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge) {edge : source.incidence.Edge}
    (hedge : edge ∈ segment.1) :
    deletion.cSkeletonEdgeMap segment =
      target.incidence.maximalOvSegmentOf (deletion.edgeMap edge) := by
  apply Subtype.ext
  apply (target.incidence.maximalOvSegmentEdges_eq_iff
    (deletion.edgeMap (Classical.choose segment.nonempty))
    (deletion.edgeMap edge)).mpr
  apply (deletion.sameMaximalOvSegment_map_iff _ _).mpr
  exact source.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
    segment (Classical.choose_spec segment.nonempty) hedge

@[simp]
theorem cSkeletonEdgeMap_maximalOvSegmentOf
    {source target : MoleculeData} (deletion : ODeletion source target)
    (edge : source.incidence.Edge) :
    deletion.cSkeletonEdgeMap
        (source.incidence.maximalOvSegmentOf edge) =
      target.incidence.maximalOvSegmentOf (deletion.edgeMap edge) :=
  deletion.cSkeletonEdgeMap_eq_maximalOvSegmentOf_of_mem _
    (source.incidence.mem_maximalOvSegmentOf edge)

/-- One O-deletion preserves the complete carrier of maximal ov-segments,
including singleton atom-free segments. -/
def cSkeletonEdgeEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) :
    source.incidence.CSkeletonEdge ≃ target.incidence.CSkeletonEdge :=
  Equiv.ofBijective deletion.cSkeletonEdgeMap ⟨by
    intro first second heq
    let firstRepresentative := Classical.choose first.nonempty
    let secondRepresentative := Classical.choose second.nonempty
    have hsameTarget : target.incidence.SameMaximalOvSegment
        (deletion.edgeMap firstRepresentative)
        (deletion.edgeMap secondRepresentative) := by
      apply (target.incidence.maximalOvSegmentEdges_eq_iff _ _).mp
      exact congrArg Subtype.val heq
    have hsameSource : source.incidence.SameMaximalOvSegment
        firstRepresentative secondRepresentative :=
      (deletion.sameMaximalOvSegment_map_iff _ _).mp hsameTarget
    apply Subtype.ext
    have hfirst : first.1 =
        (source.incidence.maximalOvSegmentOf firstRepresentative).1 :=
      congrArg Subtype.val
        (source.incidence.eq_maximalOvSegmentOf_of_mem first
          (Classical.choose_spec first.nonempty))
    have hsecond : second.1 =
        (source.incidence.maximalOvSegmentOf secondRepresentative).1 :=
      congrArg Subtype.val
        (source.incidence.eq_maximalOvSegmentOf_of_mem second
          (Classical.choose_spec second.nonempty))
    rw [hfirst, hsecond]
    exact (source.incidence.maximalOvSegmentEdges_eq_iff _ _).mpr hsameSource,
    by
      intro targetSegment
      let targetRepresentative := Classical.choose targetSegment.nonempty
      obtain ⟨sourceRepresentative, hmap⟩ :=
        deletion.edgeMap_surjective targetRepresentative
      refine ⟨source.incidence.maximalOvSegmentOf sourceRepresentative, ?_⟩
      rw [deletion.cSkeletonEdgeMap_maximalOvSegmentOf, hmap]
      exact (target.incidence.eq_maximalOvSegmentOf_of_mem targetSegment
        (Classical.choose_spec targetSegment.nonempty)).symm⟩

@[simp]
theorem cSkeletonEdgeEquiv_maximalOvSegmentOf
    {source target : MoleculeData} (deletion : ODeletion source target)
    (edge : source.incidence.Edge) :
    deletion.cSkeletonEdgeEquiv
        (source.incidence.maximalOvSegmentOf edge) =
      target.incidence.maximalOvSegmentOf (deletion.edgeMap edge) :=
  deletion.cSkeletonEdgeMap_maximalOvSegmentOf edge

/-- Side-resolved C-atom incidence with a maximal ov-segment is preserved
and reflected by the atom and segment equivalences. -/
theorem cSkeletonEdgeIncidentAtOnSide_map_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge)
    (atom : source.incidence.CAtom) (side : Side) :
    target.incidence.CSkeletonEdgeIncidentAtOnSide
        (deletion.cSkeletonEdgeEquiv segment)
        (deletion.cAtomEquiv atom).1 side ↔
      source.incidence.CSkeletonEdgeIncidentAtOnSide segment atom.1 side := by
  constructor
  · rintro ⟨targetEdge, htargetEdge, htargetIncidence⟩
    obtain ⟨sourceEdge, hsourceIncidence, hedgeMap⟩ :=
      deletion.exists_edgeAtAtomOnSide_of_target
        (deletion.cAtomEquiv atom).1 side targetEdge htargetIncidence
    have hsourceAtom :
        (deletion.atomEquiv.symm (deletion.cAtomEquiv atom).1).1 = atom.1 := by
      exact congrArg Subtype.val
        (deletion.atomEquiv.symm_apply_apply
          ⟨atom.1, deletion.cAtom_ne_site atom⟩)
    have hsourceEdge : sourceEdge ∈ segment.1 := by
      let representative := Classical.choose segment.nonempty
      have htargetSame : target.incidence.SameMaximalOvSegment
          (deletion.edgeMap representative) (deletion.edgeMap sourceEdge) := by
        rw [hedgeMap]
        have hmapSegment : deletion.cSkeletonEdgeEquiv segment =
            target.incidence.maximalOvSegmentOf
              (deletion.edgeMap representative) :=
          deletion.cSkeletonEdgeMap_eq_maximalOvSegmentOf_of_mem
            segment (Classical.choose_spec segment.nonempty)
        have : targetEdge ∈
            (target.incidence.maximalOvSegmentOf
              (deletion.edgeMap representative)).1 := by
          simpa [hmapSegment] using htargetEdge
        exact (target.incidence.mem_maximalOvSegmentEdges _ _).mp this
      have hsourceSame :=
        (deletion.sameMaximalOvSegment_map_iff _ _).mp htargetSame
      have hrepresentative : representative ∈ segment.1 :=
        Classical.choose_spec segment.nonempty
      have hsegmentEq : segment =
          source.incidence.maximalOvSegmentOf representative :=
        source.incidence.eq_maximalOvSegmentOf_of_mem segment hrepresentative
      rw [hsegmentEq]
      change sourceEdge ∈
        source.incidence.maximalOvSegmentEdges representative
      rw [source.incidence.mem_maximalOvSegmentEdges]
      exact hsourceSame
    refine ⟨sourceEdge, hsourceEdge, ?_⟩
    simpa [hsourceAtom] using hsourceIncidence
  · rintro ⟨sourceEdge, hsourceEdge, hsourceIncidence⟩
    refine ⟨deletion.edgeMap sourceEdge, ?_, ?_⟩
    · have hmap := deletion.cSkeletonEdgeMap_eq_maximalOvSegmentOf_of_mem
          segment hsourceEdge
      change deletion.edgeMap sourceEdge ∈
        (deletion.cSkeletonEdgeMap segment).1
      rw [hmap]
      exact target.incidence.mem_maximalOvSegmentOf _
    · exact deletion.edgeAtAtomOnSide_map atom.1
        (deletion.cAtom_ne_site atom) hsourceIncidence

/-- Unoriented C-atom incidence is preserved and reflected. -/
theorem cSkeletonEdgeIncidentAt_map_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge)
    (atom : source.incidence.CAtom) :
    target.incidence.CSkeletonEdgeIncidentAt
        (deletion.cSkeletonEdgeEquiv segment)
        (deletion.cAtomEquiv atom).1 ↔
      source.incidence.CSkeletonEdgeIncidentAt segment atom.1 := by
  constructor
  · rintro ⟨side, hside⟩
    exact ⟨side, (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff
      segment atom side).mp hside⟩
  · rintro ⟨side, hside⟩
    exact ⟨side, (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff
      segment atom side).mpr hside⟩

/-- Membership in the finite endpoint set of a C-skeleton edge is preserved
and reflected.  The statement preserves loops because the atom equivalence
is injective; the two boundary slots are handled separately below. -/
theorem mem_cSkeletonEndpoints_map_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge)
    (atom : source.incidence.CAtom) :
    deletion.cAtomEquiv atom ∈ target.incidence.cSkeletonEndpoints
        deletion.targetWellFormed.linePathWellFormed
        (deletion.cSkeletonEdgeEquiv segment) ↔
      atom ∈ source.incidence.cSkeletonEndpoints
        deletion.sourceWellFormed.linePathWellFormed segment := by
  rw [target.incidence.mem_cSkeletonEndpoints_iff_cSkeletonEdgeIncidentAt,
    source.incidence.mem_cSkeletonEndpoints_iff_cSkeletonEdgeIncidentAt]
  exact deletion.cSkeletonEdgeIncidentAt_map_iff segment atom

/-! ## Boundary slots and C-skeleton bonds -/

/-- The lower C-boundary slot of a represented C-skeleton edge. -/
abbrev CSkeletonLowerCAtom {source : MoleculeData}
    (hpath : source.incidence.LinePathWellFormed)
    (segment : source.incidence.CSkeletonEdge) :=
  {atom : source.incidence.CAtom //
    atom ∈ source.incidence.cAtomsAtEdgeSide
      (source.incidence.orientedCSkeletonEdge hpath segment).firstEdge .top}

/-- The upper C-boundary slot of a represented C-skeleton edge. -/
abbrev CSkeletonUpperCAtom {source : MoleculeData}
    (hpath : source.incidence.LinePathWellFormed)
    (segment : source.incidence.CSkeletonEdge) :=
  {atom : source.incidence.CAtom //
    atom ∈ source.incidence.cAtomsAtEdgeSide
      (source.incidence.orientedCSkeletonEdge hpath segment).lastEdge .bottom}

/-- A C-atom occupies the target lower boundary slot exactly when its source
preimage occupies the source lower boundary slot. -/
theorem mem_lowerBoundary_map_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge)
    (atom : source.incidence.CAtom) :
    deletion.cAtomEquiv atom ∈ target.incidence.cAtomsAtEdgeSide
        (target.incidence.orientedCSkeletonEdge
          deletion.targetWellFormed.linePathWellFormed
          (deletion.cSkeletonEdgeEquiv segment)).firstEdge .top ↔
      atom ∈ source.incidence.cAtomsAtEdgeSide
        (source.incidence.orientedCSkeletonEdge
          deletion.sourceWellFormed.linePathWellFormed segment).firstEdge .top := by
  let sourceOriented := source.incidence.orientedCSkeletonEdge
    deletion.sourceWellFormed.linePathWellFormed segment
  let targetOriented := target.incidence.orientedCSkeletonEdge
    deletion.targetWellFormed.linePathWellFormed
      (deletion.cSkeletonEdgeEquiv segment)
  rw [source.incidence.mem_cAtomsAtEdgeSide,
    target.incidence.mem_cAtomsAtEdgeSide]
  constructor
  · intro htarget
    have htargetFirst : targetOriented.firstEdge ∈
        (deletion.cSkeletonEdgeEquiv segment).1 := by
      have : targetOriented.firstEdge ∈ targetOriented.edges.toFinset := by
        simpa using targetOriented.firstEdge_mem
      simpa [targetOriented,
        target.incidence.orientedCSkeletonEdge_toFinset
          deletion.targetWellFormed.linePathWellFormed
            (deletion.cSkeletonEdgeEquiv segment)] using this
    have htargetIncident :
        target.incidence.CSkeletonEdgeIncidentAtOnSide
          (deletion.cSkeletonEdgeEquiv segment)
          (deletion.cAtomEquiv atom).1 .top :=
      ⟨targetOriented.firstEdge, htargetFirst, htarget⟩
    rcases (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff
      segment atom .top).mp htargetIncident with
      ⟨sourceEdge, hsourceEdge, hsourceIncidence⟩
    have hsourceEdgeOriented : sourceEdge ∈ sourceOriented.edges := by
      have : sourceEdge ∈ sourceOriented.edges.toFinset := by
        simpa [sourceOriented,
          source.incidence.orientedCSkeletonEdge_toFinset
            deletion.sourceWellFormed.linePathWellFormed segment]
          using hsourceEdge
      simpa using this
    have hedgeFirst := sourceOriented.eq_firstEdge_of_cAtom_top_incidence
      deletion.sourceWellFormed.linePathWellFormed atom
        hsourceEdgeOriented hsourceIncidence
    simpa [hedgeFirst] using hsourceIncidence
  · intro hsource
    have hsourceFirst : sourceOriented.firstEdge ∈ segment.1 := by
      have : sourceOriented.firstEdge ∈ sourceOriented.edges.toFinset := by
        simpa using sourceOriented.firstEdge_mem
      simpa [sourceOriented,
        source.incidence.orientedCSkeletonEdge_toFinset
          deletion.sourceWellFormed.linePathWellFormed segment] using this
    have hsourceIncident :
        source.incidence.CSkeletonEdgeIncidentAtOnSide segment atom.1 .top :=
      ⟨sourceOriented.firstEdge, hsourceFirst, hsource⟩
    rcases (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff
      segment atom .top).mpr hsourceIncident with
      ⟨targetEdge, htargetEdge, htargetIncidence⟩
    have htargetEdgeOriented : targetEdge ∈ targetOriented.edges := by
      have : targetEdge ∈ targetOriented.edges.toFinset := by
        simpa [targetOriented,
          target.incidence.orientedCSkeletonEdge_toFinset
            deletion.targetWellFormed.linePathWellFormed
              (deletion.cSkeletonEdgeEquiv segment)] using htargetEdge
      simpa using this
    have hedgeFirst := targetOriented.eq_firstEdge_of_cAtom_top_incidence
      deletion.targetWellFormed.linePathWellFormed
        (deletion.cAtomEquiv atom) htargetEdgeOriented htargetIncidence
    simpa [hedgeFirst] using htargetIncidence

/-- A C-atom occupies the target upper boundary slot exactly when its source
preimage occupies the source upper boundary slot. -/
theorem mem_upperBoundary_map_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge)
    (atom : source.incidence.CAtom) :
    deletion.cAtomEquiv atom ∈ target.incidence.cAtomsAtEdgeSide
        (target.incidence.orientedCSkeletonEdge
          deletion.targetWellFormed.linePathWellFormed
          (deletion.cSkeletonEdgeEquiv segment)).lastEdge .bottom ↔
      atom ∈ source.incidence.cAtomsAtEdgeSide
        (source.incidence.orientedCSkeletonEdge
          deletion.sourceWellFormed.linePathWellFormed segment).lastEdge .bottom := by
  let sourceOriented := source.incidence.orientedCSkeletonEdge
    deletion.sourceWellFormed.linePathWellFormed segment
  let targetOriented := target.incidence.orientedCSkeletonEdge
    deletion.targetWellFormed.linePathWellFormed
      (deletion.cSkeletonEdgeEquiv segment)
  rw [source.incidence.mem_cAtomsAtEdgeSide,
    target.incidence.mem_cAtomsAtEdgeSide]
  constructor
  · intro htarget
    have htargetLast : targetOriented.lastEdge ∈
        (deletion.cSkeletonEdgeEquiv segment).1 := by
      have : targetOriented.lastEdge ∈ targetOriented.edges.toFinset := by
        simpa using targetOriented.lastEdge_mem
      simpa [targetOriented,
        target.incidence.orientedCSkeletonEdge_toFinset
          deletion.targetWellFormed.linePathWellFormed
            (deletion.cSkeletonEdgeEquiv segment)] using this
    have htargetIncident :
        target.incidence.CSkeletonEdgeIncidentAtOnSide
          (deletion.cSkeletonEdgeEquiv segment)
          (deletion.cAtomEquiv atom).1 .bottom :=
      ⟨targetOriented.lastEdge, htargetLast, htarget⟩
    rcases (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff
      segment atom .bottom).mp htargetIncident with
      ⟨sourceEdge, hsourceEdge, hsourceIncidence⟩
    have hsourceEdgeOriented : sourceEdge ∈ sourceOriented.edges := by
      have : sourceEdge ∈ sourceOriented.edges.toFinset := by
        simpa [sourceOriented,
          source.incidence.orientedCSkeletonEdge_toFinset
            deletion.sourceWellFormed.linePathWellFormed segment]
          using hsourceEdge
      simpa using this
    have hedgeLast := sourceOriented.eq_lastEdge_of_cAtom_bottom_incidence
      deletion.sourceWellFormed.linePathWellFormed atom
        hsourceEdgeOriented hsourceIncidence
    simpa [hedgeLast] using hsourceIncidence
  · intro hsource
    have hsourceLast : sourceOriented.lastEdge ∈ segment.1 := by
      have : sourceOriented.lastEdge ∈ sourceOriented.edges.toFinset := by
        simpa using sourceOriented.lastEdge_mem
      simpa [sourceOriented,
        source.incidence.orientedCSkeletonEdge_toFinset
          deletion.sourceWellFormed.linePathWellFormed segment] using this
    have hsourceIncident :
        source.incidence.CSkeletonEdgeIncidentAtOnSide segment atom.1 .bottom :=
      ⟨sourceOriented.lastEdge, hsourceLast, hsource⟩
    rcases (deletion.cSkeletonEdgeIncidentAtOnSide_map_iff
      segment atom .bottom).mpr hsourceIncident with
      ⟨targetEdge, htargetEdge, htargetIncidence⟩
    have htargetEdgeOriented : targetEdge ∈ targetOriented.edges := by
      have : targetEdge ∈ targetOriented.edges.toFinset := by
        simpa [targetOriented,
          target.incidence.orientedCSkeletonEdge_toFinset
            deletion.targetWellFormed.linePathWellFormed
              (deletion.cSkeletonEdgeEquiv segment)] using htargetEdge
      simpa using this
    have hedgeLast := targetOriented.eq_lastEdge_of_cAtom_bottom_incidence
      deletion.targetWellFormed.linePathWellFormed
        (deletion.cAtomEquiv atom) htargetEdgeOriented htargetIncidence
    simpa [hedgeLast] using htargetIncidence

/-- Exact equivalence of the lower boundary-slot C-atom carriers. -/
def cSkeletonLowerCAtomEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge) :
    CSkeletonLowerCAtom deletion.sourceWellFormed.linePathWellFormed segment ≃
    CSkeletonLowerCAtom deletion.targetWellFormed.linePathWellFormed
        (deletion.cSkeletonEdgeEquiv segment) where
  toFun atom := ⟨deletion.cAtomEquiv atom.1,
    (deletion.mem_lowerBoundary_map_iff segment atom.1).mpr atom.2⟩
  invFun atom := ⟨deletion.cAtomEquiv.symm atom.1, by
    have hmap := (deletion.mem_lowerBoundary_map_iff segment
      (deletion.cAtomEquiv.symm atom.1)).mp (by simp)
    exact hmap⟩
  left_inv atom := by
    apply Subtype.ext
    exact deletion.cAtomEquiv.symm_apply_apply atom.1
  right_inv atom := by
    apply Subtype.ext
    exact deletion.cAtomEquiv.apply_symm_apply atom.1

/-- Exact equivalence of the upper boundary-slot C-atom carriers. -/
def cSkeletonUpperCAtomEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge) :
    CSkeletonUpperCAtom deletion.sourceWellFormed.linePathWellFormed segment ≃
      CSkeletonUpperCAtom deletion.targetWellFormed.linePathWellFormed
        (deletion.cSkeletonEdgeEquiv segment) where
  toFun atom := ⟨deletion.cAtomEquiv atom.1,
    (deletion.mem_upperBoundary_map_iff segment atom.1).mpr atom.2⟩
  invFun atom := ⟨deletion.cAtomEquiv.symm atom.1, by
    have hmap := (deletion.mem_upperBoundary_map_iff segment
      (deletion.cAtomEquiv.symm atom.1)).mp (by simp)
    exact hmap⟩
  left_inv atom := by
    apply Subtype.ext
    exact deletion.cAtomEquiv.symm_apply_apply atom.1
  right_inv atom := by
    apply Subtype.ext
    exact deletion.cAtomEquiv.apply_symm_apply atom.1

/-- A single O-deletion preserves the two boundary-slot counts of every
C-skeleton edge.  The slots are counted separately, so loops remain bonds. -/
theorem cSkeletonEndpointSlotNumber_map
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge) :
    target.incidence.cSkeletonEndpointSlotNumber
        deletion.targetWellFormed.linePathWellFormed
        (deletion.cSkeletonEdgeEquiv segment) =
      source.incidence.cSkeletonEndpointSlotNumber
        deletion.sourceWellFormed.linePathWellFormed segment := by
  change
    (target.incidence.cAtomsAtEdgeSide
        (target.incidence.orientedCSkeletonEdge
          deletion.targetWellFormed.linePathWellFormed
          (deletion.cSkeletonEdgeEquiv segment)).firstEdge .top).card +
      (target.incidence.cAtomsAtEdgeSide
        (target.incidence.orientedCSkeletonEdge
          deletion.targetWellFormed.linePathWellFormed
          (deletion.cSkeletonEdgeEquiv segment)).lastEdge .bottom).card =
    (source.incidence.cAtomsAtEdgeSide
        (source.incidence.orientedCSkeletonEdge
          deletion.sourceWellFormed.linePathWellFormed segment).firstEdge
          .top).card +
      (source.incidence.cAtomsAtEdgeSide
        (source.incidence.orientedCSkeletonEdge
          deletion.sourceWellFormed.linePathWellFormed segment).lastEdge
          .bottom).card
  apply congrArg₂ Nat.add
  · calc
      (target.incidence.cAtomsAtEdgeSide
          (target.incidence.orientedCSkeletonEdge
            deletion.targetWellFormed.linePathWellFormed
            (deletion.cSkeletonEdgeEquiv segment)).firstEdge .top).card =
          Fintype.card (CSkeletonLowerCAtom
            deletion.targetWellFormed.linePathWellFormed
              (deletion.cSkeletonEdgeEquiv segment)) :=
        (Fintype.card_coe _).symm
      _ = Fintype.card (CSkeletonLowerCAtom
            deletion.sourceWellFormed.linePathWellFormed segment) :=
        Fintype.card_congr (deletion.cSkeletonLowerCAtomEquiv segment).symm
      _ = (source.incidence.cAtomsAtEdgeSide
          (source.incidence.orientedCSkeletonEdge
            deletion.sourceWellFormed.linePathWellFormed segment).firstEdge
            .top).card := Fintype.card_coe _
  · calc
      (target.incidence.cAtomsAtEdgeSide
          (target.incidence.orientedCSkeletonEdge
            deletion.targetWellFormed.linePathWellFormed
            (deletion.cSkeletonEdgeEquiv segment)).lastEdge .bottom).card =
          Fintype.card (CSkeletonUpperCAtom
            deletion.targetWellFormed.linePathWellFormed
              (deletion.cSkeletonEdgeEquiv segment)) :=
        (Fintype.card_coe _).symm
      _ = Fintype.card (CSkeletonUpperCAtom
            deletion.sourceWellFormed.linePathWellFormed segment) :=
        Fintype.card_congr (deletion.cSkeletonUpperCAtomEquiv segment).symm
      _ = (source.incidence.cAtomsAtEdgeSide
          (source.incidence.orientedCSkeletonEdge
            deletion.sourceWellFormed.linePathWellFormed segment).lastEdge
            .bottom).card := Fintype.card_coe _

/-- The post-deletion edge form is preserved exactly. -/
theorem cSkeletonEdgeForm_map
    {source target : MoleculeData} (deletion : ODeletion source target)
    (segment : source.incidence.CSkeletonEdge) :
    target.incidence.cSkeletonEdgeForm
        deletion.targetWellFormed.linePathWellFormed
        (deletion.cSkeletonEdgeEquiv segment) =
      source.incidence.cSkeletonEdgeForm
        deletion.sourceWellFormed.linePathWellFormed segment := by
  unfold RawIncidence.cSkeletonEdgeForm
  rw [deletion.cSkeletonEndpointSlotNumber_map segment]

/-- Exact equivalence of post-deletion bond identities.  Parallel bonds and
loops remain distinct because the equivalence acts on maximal-segment
identities, not endpoint pairs. -/
def cSkeletonBondEquiv
    {source target : MoleculeData} (deletion : ODeletion source target) :
    source.incidence.CSkeletonBond
        deletion.sourceWellFormed.linePathWellFormed ≃
      target.incidence.CSkeletonBond
        deletion.targetWellFormed.linePathWellFormed where
  toFun bond := ⟨deletion.cSkeletonEdgeEquiv bond.1, by
    rw [deletion.cSkeletonEdgeForm_map]
    exact bond.2⟩
  invFun bond := ⟨deletion.cSkeletonEdgeEquiv.symm bond.1, by
    have hmap := deletion.cSkeletonEdgeForm_map
      (deletion.cSkeletonEdgeEquiv.symm bond.1)
    rw [deletion.cSkeletonEdgeEquiv.apply_symm_apply] at hmap
    exact hmap.symm.trans bond.2⟩
  left_inv bond := by
    apply Subtype.ext
    exact deletion.cSkeletonEdgeEquiv.symm_apply_apply bond.1
  right_inv bond := by
    apply Subtype.ext
    exact deletion.cSkeletonEdgeEquiv.apply_symm_apply bond.1

@[simp]
theorem cSkeletonBondEquiv_coe
    {source target : MoleculeData} (deletion : ODeletion source target)
    (bond : source.incidence.CSkeletonBond
      deletion.sourceWellFormed.linePathWellFormed) :
    (deletion.cSkeletonBondEquiv bond).1 =
      deletion.cSkeletonEdgeEquiv bond.1 :=
  rfl

end

end ODeletion

end Boltzmann.Molecule
