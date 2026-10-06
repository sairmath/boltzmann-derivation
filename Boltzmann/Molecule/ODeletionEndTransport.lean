module

public import Boltzmann.Molecule.ODeletionAtSiteCompletionBoundary

/-!
# Endpoint transport for canonical raw O-deletion

This module derives endpoint transport only from the raw surgery package and
source well-formedness.  It does not construct target well-formedness.
Maximal ov-segment preservation is derived separately from the raw surgery's
exact incidence maps and edge quotient.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletionRawIncidenceAtSiteResult

variable {source : MoleculeData}
  {site : ODeletionSite source.incidence}
  (result : ODeletionRawIncidenceAtSiteResult source.incidence site)
  (sourceWellFormed : source.WellFormed)

private theorem edgeMap_eq_of_retained_left
    {first second : source.incidence.Edge}
    (firstRetained : first ∉ site.removedEdges)
    (maps_eq : result.edgeMap first = result.edgeMap second) :
    first = second := by
  rcases (result.edgeMap_eq_iff first second).mp maps_eq with
    rfl | firstStrand | secondStrand
  · rfl
  · exact False.elim (firstRetained (by
      rcases (show first = site.first.lower ∨ first = site.first.upper by
        simpa [OStrandAt.edges] using firstStrand.1) with h | h <;>
        simp [ODeletionSite.removedEdges, h]))
  · exact False.elim (firstRetained (by
      rcases (show first = site.second.lower ∨ first = site.second.upper by
        simpa [OStrandAt.edges] using secondStrand.1) with h | h <;>
        simp [ODeletionSite.removedEdges, h]))

private theorem port_retained_of_edge_retained
    {port : source.incidence.Port}
    (edgeRetained : source.incidence.portEdge port ∉ site.removedEdges) :
    source.incidence.portAtom port ≠ site.atom := by
  intro atom_eq
  have incidence : source.incidence.EdgeAtAtomOnSide site.atom
      (source.incidence.portSide port) (source.incidence.portEdge port) := by
    rw [source.incidence.edgeAtAtomOnSide_iff]
    exact ⟨port, atom_eq, rfl, rfl⟩
  exact edgeRetained (site.edgeAtAtom_mem_removedEdges incidence)

private theorem target_edgeAtAtomOnSide_of_retained_port
    (port : RetainedODeletionPort site) :
    result.target.EdgeAtAtomOnSide
      (result.atomEquiv
        ⟨source.incidence.portAtom port.1, port.2⟩)
      (source.incidence.portSide port.1)
      (result.edgeMap (source.incidence.portEdge port.1)) := by
  rw [result.target.edgeAtAtomOnSide_iff]
  exact ⟨result.portEquiv port, result.portAtom_map port,
    result.portSide_map port, result.portEdge_map port⟩

private theorem target_isBottomEnd_of_retained_source
    (endEdge : source.incidence.BottomEnd)
    (edgeRetained : endEdge.1 ∉ site.removedEdges) :
    result.target.IsBottomEnd (result.edgeMap endEdge.1) := by
  rcases (source.incidence.isBottomEnd_iff endEdge.1).mp endEdge.2 with
    ⟨sourceEnd, sourceEmpty | ⟨port, portMem, portSide⟩⟩
  · have targetForm := result.survivingEdgeForm_map
        ⟨endEdge.1, edgeRetained⟩
    have targetEmpty : result.target.edgeForm (result.edgeMap endEdge.1) =
        .emptyEnd := targetForm.trans sourceEmpty
    exact result.target.isBottomEnd_of_emptyEnd targetEmpty
  · have portEdge : source.incidence.portEdge port = endEdge.1 :=
      (source.incidence.mem_portsOfEdge endEdge.1 port).mp portMem
    have portRetained : source.incidence.portAtom port ≠ site.atom :=
      port_retained_of_edge_retained (site := site) (by
        simpa only [portEdge] using edgeRetained)
    let retainedPort : RetainedODeletionPort site := ⟨port, portRetained⟩
    have targetForm := result.survivingEdgeForm_map
      ⟨endEdge.1, edgeRetained⟩
    rw [result.target.isBottomEnd_iff]
    refine ⟨?_, Or.inr ⟨result.portEquiv retainedPort, ?_, ?_⟩⟩
    · simpa [targetForm] using sourceEnd
    · rw [result.target.mem_portsOfEdge]
      rw [result.portEdge_map retainedPort, portEdge]
    · exact result.portSide_map retainedPort |>.trans portSide

private theorem bottom_port_retained_of_bond_top_incidence
    {edge : source.incidence.Edge}
    (edgeBond : source.incidence.edgeForm edge = .bond)
    (topIncidence : source.incidence.EdgeAtAtomOnSide site.atom .top edge) :
    source.incidence.portAtom
        (sourceWellFormed.bondOrientation.portOnSide ⟨edge, edgeBond⟩
          .bottom) ≠ site.atom := by
  intro atom_eq
  have bottomIncidence :
      source.incidence.EdgeAtAtomOnSide site.atom .bottom edge := by
    rw [source.incidence.edgeAtAtomOnSide_iff]
    exact ⟨sourceWellFormed.bondOrientation.portOnSide
        ⟨edge, edgeBond⟩ .bottom,
      atom_eq,
      sourceWellFormed.bondOrientation.portSide_portOnSide
        ⟨edge, edgeBond⟩ .bottom,
      sourceWellFormed.bondOrientation.portEdge_portOnSide
        ⟨edge, edgeBond⟩ .bottom⟩
  have parent : source.incidence.Parent site.atom site.atom :=
    ⟨edge, edgeBond, bottomIncidence, topIncidence⟩
  exact sourceWellFormed.parentAcyclic.parent_ne parent rfl

private theorem top_port_retained_of_bond_bottom_incidence
    {edge : source.incidence.Edge}
    (edgeBond : source.incidence.edgeForm edge = .bond)
    (bottomIncidence :
      source.incidence.EdgeAtAtomOnSide site.atom .bottom edge) :
    source.incidence.portAtom
        (sourceWellFormed.bondOrientation.portOnSide ⟨edge, edgeBond⟩
          .top) ≠ site.atom := by
  intro atom_eq
  have topIncidence :
      source.incidence.EdgeAtAtomOnSide site.atom .top edge := by
    rw [source.incidence.edgeAtAtomOnSide_iff]
    exact ⟨sourceWellFormed.bondOrientation.portOnSide
        ⟨edge, edgeBond⟩ .top,
      atom_eq,
      sourceWellFormed.bondOrientation.portSide_portOnSide
        ⟨edge, edgeBond⟩ .top,
      sourceWellFormed.bondOrientation.portEdge_portOnSide
        ⟨edge, edgeBond⟩ .top⟩
  have parent : source.incidence.Parent site.atom site.atom :=
    ⟨edge, edgeBond, bottomIncidence, topIncidence⟩
  exact sourceWellFormed.parentAcyclic.parent_ne parent rfl

private theorem target_isBottomEnd_edgeMap_lower_of_splice
    {lower upper : source.incidence.Edge}
    (wellFormed : source.WellFormed)
    (serial : source.incidence.SerialAt site.atom lower upper)
    (maps_eq : result.edgeMap upper = result.edgeMap lower)
    (splice : OSpliceEdgeForms
      (source.incidence.edgeForm lower)
      (source.incidence.edgeForm upper)
      (result.target.edgeForm (result.edgeMap lower)))
    (sourceEnd : source.incidence.IsBottomEnd lower) :
    result.target.IsBottomEnd (result.edgeMap lower) := by
  rcases splice.exact_cases with
    bondBond | bondFree | freeBond | freeFree
  · have sourceNotEnd :
        ¬ source.incidence.IsBottomEnd lower := by
      rw [source.incidence.isBottomEnd_iff]
      simp [bondBond.1]
    exact False.elim (sourceNotEnd sourceEnd)
  · have sourceNotEnd :
        ¬ source.incidence.IsBottomEnd lower := by
      rw [source.incidence.isBottomEnd_iff]
      simp [bondFree.1]
    exact False.elim (sourceNotEnd sourceEnd)
  · let orientation : source.incidence.BondOrientationWellFormed :=
      wellFormed.bondOrientation
    let sourcePort : source.incidence.Port :=
      orientation.portOnSide
        (⟨upper, freeBond.2.1⟩ : source.incidence.BondEdge) .bottom
    have sourcePortRetained :
        source.incidence.portAtom sourcePort ≠ site.atom :=
      bottom_port_retained_of_bond_top_incidence (site := site)
        wellFormed
        freeBond.2.1 serial.2.1
    let retainedPort : RetainedODeletionPort site :=
      ⟨sourcePort, sourcePortRetained⟩
    rw [result.target.isBottomEnd_iff]
    refine ⟨?_, Or.inr ⟨result.portEquiv retainedPort, ?_, ?_⟩⟩
    · simp [freeBond.2.2]
    · rw [result.target.mem_portsOfEdge]
      calc
        result.target.portEdge (result.portEquiv retainedPort) =
            result.edgeMap (source.incidence.portEdge sourcePort) :=
          result.portEdge_map retainedPort
        _ = result.edgeMap upper := by
          rw [orientation.portEdge_portOnSide]
        _ = result.edgeMap lower := maps_eq
    · calc
        result.target.portSide (result.portEquiv retainedPort) =
            source.incidence.portSide sourcePort :=
          result.portSide_map retainedPort
        _ = .bottom := orientation.portSide_portOnSide
          ⟨upper, freeBond.2.1⟩ .bottom
  · exact result.target.isBottomEnd_of_emptyEnd freeFree.2.2

private theorem source_isBottomEnd_of_retained_target
    {edge : source.incidence.Edge}
    (edgeRetained : edge ∉ site.removedEdges)
    (targetEnd : result.target.IsBottomEnd (result.edgeMap edge)) :
    source.incidence.IsBottomEnd edge := by
  have formMap := result.survivingEdgeForm_map ⟨edge, edgeRetained⟩
  rcases (result.target.isBottomEnd_iff (result.edgeMap edge)).mp targetEnd with
    ⟨targetEndForm, targetEmpty | ⟨targetPort, targetPortMem,
      targetPortSide⟩⟩
  · have sourceEmpty : source.incidence.edgeForm edge = .emptyEnd :=
      formMap.symm.trans targetEmpty
    exact source.incidence.isBottomEnd_of_emptyEnd sourceEmpty
  · let retainedPort := result.portEquiv.symm targetPort
    have targetPort_eq : result.portEquiv retainedPort = targetPort :=
      result.portEquiv.apply_symm_apply targetPort
    have targetPortEdge :
        result.target.portEdge targetPort = result.edgeMap edge :=
      (result.target.mem_portsOfEdge (result.edgeMap edge) targetPort).mp
        targetPortMem
    have sourcePortEdge :
        source.incidence.portEdge retainedPort.1 = edge := by
      apply (result.edgeMap_eq_of_retained_left edgeRetained (by
        calc
          result.edgeMap edge = result.target.portEdge targetPort :=
            targetPortEdge.symm
          _ = result.target.portEdge (result.portEquiv retainedPort) := by
            rw [targetPort_eq]
          _ = result.edgeMap
              (source.incidence.portEdge retainedPort.1) :=
            result.portEdge_map retainedPort)).symm
    have sourcePortSide :
        source.incidence.portSide retainedPort.1 = .bottom := by
      calc
        source.incidence.portSide retainedPort.1 =
            result.target.portSide (result.portEquiv retainedPort) :=
          (result.portSide_map retainedPort).symm
        _ = result.target.portSide targetPort := by rw [targetPort_eq]
        _ = .bottom := targetPortSide
    have targetForms :=
      (result.target.mem_endEdges (result.edgeMap edge)).mp targetEndForm
    have sourceForms :
        source.incidence.edgeForm edge = .nonemptyEnd .free ∨
          source.incidence.edgeForm edge = .nonemptyEnd .fixed ∨
          source.incidence.edgeForm edge = .emptyEnd := by
      simpa only [formMap] using targetForms
    rw [source.incidence.isBottomEnd_iff]
    refine ⟨(source.incidence.mem_endEdges edge).mpr sourceForms,
      Or.inr ⟨retainedPort.1, ?_, sourcePortSide⟩⟩
    rw [source.incidence.mem_portsOfEdge]
    exact sourcePortEdge

private theorem edgeMap_fiber_first
    (edge : source.incidence.Edge)
    (maps_eq : result.edgeMap edge = result.edgeMap site.first.lower) :
    edge = site.first.lower ∨ edge = site.first.upper := by
  rcases (result.edgeMap_eq_iff edge site.first.lower).mp maps_eq with
    h | hFirst | hSecond
  · exact Or.inl h
  · simpa [OStrandAt.edges] using hFirst.1
  · exact False.elim
      ((Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
        site.first.lower_mem_edges hSecond.2)

private theorem edgeMap_fiber_second
    (edge : source.incidence.Edge)
    (maps_eq : result.edgeMap edge = result.edgeMap site.second.lower) :
    edge = site.second.lower ∨ edge = site.second.upper := by
  rcases (result.edgeMap_eq_iff edge site.second.lower).mp maps_eq with
    h | hFirst | hSecond
  · exact Or.inl h
  · exact False.elim
      ((Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
        hFirst.2 site.second.lower_mem_edges)
  · simpa [OStrandAt.edges] using hSecond.1

private theorem source_isBottomEnd_of_free_bottom_incidence
    {edge : source.incidence.Edge} {atom : source.incidence.Atom}
    (edgeFree : source.incidence.edgeForm edge = .nonemptyEnd .free)
    (incidence :
      source.incidence.EdgeAtAtomOnSide atom .bottom edge) :
    source.incidence.IsBottomEnd edge := by
  rcases (source.incidence.edgeAtAtomOnSide_iff
      atom .bottom edge).mp incidence with
    ⟨port, _, portSide, portEdge⟩
  rw [source.incidence.isBottomEnd_iff]
  refine ⟨by simp [edgeFree], Or.inr ⟨port, ?_, portSide⟩⟩
  rw [source.incidence.mem_portsOfEdge]
  exact portEdge

private theorem exists_source_bottomEnd_preimage_edgeMap_lower_of_splice
    {lower upper : source.incidence.Edge}
    (wellFormed : source.WellFormed)
    (serial : source.incidence.SerialAt site.atom lower upper)
    (fiber : ∀ edge, result.edgeMap edge = result.edgeMap lower →
      edge = lower ∨ edge = upper)
    (splice : OSpliceEdgeForms
      (source.incidence.edgeForm lower)
      (source.incidence.edgeForm upper)
      (result.target.edgeForm (result.edgeMap lower)))
    (targetEnd : result.target.IsBottomEnd (result.edgeMap lower)) :
    ∃ sourceEnd : source.incidence.BottomEnd,
      result.edgeMap sourceEnd.1 = result.edgeMap lower := by
  rcases splice.exact_cases with
    bondBond | bondFree | freeBond | freeFree
  · have targetNotEnd :
        ¬ result.target.IsBottomEnd (result.edgeMap lower) := by
      rw [result.target.isBottomEnd_iff]
      simp [bondBond.2.2]
    exact False.elim (targetNotEnd targetEnd)
  · rcases (result.target.isBottomEnd_iff
        (result.edgeMap lower)).mp targetEnd with
      ⟨_, targetEmpty | ⟨targetPort, targetPortMem, targetPortSide⟩⟩
    · simp [bondFree.2.2] at targetEmpty
    · let retainedPort := result.portEquiv.symm targetPort
      have targetPort_eq : result.portEquiv retainedPort = targetPort :=
        result.portEquiv.apply_symm_apply targetPort
      have sourcePortSide :
          source.incidence.portSide retainedPort.1 = .bottom := by
        calc
          source.incidence.portSide retainedPort.1 =
              result.target.portSide (result.portEquiv retainedPort) :=
            (result.portSide_map retainedPort).symm
          _ = result.target.portSide targetPort := by rw [targetPort_eq]
          _ = .bottom := targetPortSide
      have targetPortEdge :
          result.target.portEdge targetPort = result.edgeMap lower :=
        (result.target.mem_portsOfEdge (result.edgeMap lower) targetPort).mp
          targetPortMem
      have sourcePortMap :
          result.edgeMap (source.incidence.portEdge retainedPort.1) =
            result.edgeMap lower := by
        calc
          result.edgeMap (source.incidence.portEdge retainedPort.1) =
              result.target.portEdge (result.portEquiv retainedPort) :=
            (result.portEdge_map retainedPort).symm
          _ = result.target.portEdge targetPort := by rw [targetPort_eq]
          _ = result.edgeMap lower := targetPortEdge
      have sourceIncidence : source.incidence.EdgeAtAtomOnSide
          (source.incidence.portAtom retainedPort.1) .bottom
          (source.incidence.portEdge retainedPort.1) := by
        rw [source.incidence.edgeAtAtomOnSide_iff]
        exact ⟨retainedPort.1, rfl, sourcePortSide, rfl⟩
      rcases fiber (source.incidence.portEdge retainedPort.1) sourcePortMap with
        sourceEdge_eq | sourceEdge_eq
      · have atom_eq := wellFormed.linePathWellFormed
            |>.eq_atom_of_edgeAtAtomOnSide
              (sourceEdge_eq ▸ sourceIncidence) serial.1
        exact False.elim (retainedPort.2 atom_eq)
      · have sourceUpperBottom : source.incidence.IsBottomEnd upper :=
          source_isBottomEnd_of_free_bottom_incidence
            bondFree.2.1 (sourceEdge_eq ▸ sourceIncidence)
        exact False.elim
          (wellFormed.linePathWellFormed
            |>.not_edgeAtAtomOnSide_top_of_bottomEnd sourceUpperBottom
              (by simp [bondFree.2.1]) site.atom serial.2.1)
  · exact ⟨⟨lower,
        source_isBottomEnd_of_free_bottom_incidence
          freeBond.1 serial.1⟩, rfl⟩
  · exact ⟨⟨lower,
        source_isBottomEnd_of_free_bottom_incidence
          freeFree.1 serial.1⟩, rfl⟩

private theorem exists_source_bottomEnd_preimage_firstReplacement
    (wellFormed : source.WellFormed)
    (targetEnd : result.target.IsBottomEnd result.firstReplacement) :
    ∃ sourceEnd : source.incidence.BottomEnd,
      result.edgeMap sourceEnd.1 = result.firstReplacement := by
  have targetEndLower : result.target.IsBottomEnd
      (result.edgeMap site.first.lower) := by
    rw [result.edgeMap_first_lower]
    exact targetEnd
  have splice : OSpliceEdgeForms
      (source.incidence.edgeForm site.first.lower)
      (source.incidence.edgeForm site.first.upper)
      (result.target.edgeForm (result.edgeMap site.first.lower)) := by
    simpa only [result.edgeMap_first_lower] using result.firstReplacementForm
  rcases result.exists_source_bottomEnd_preimage_edgeMap_lower_of_splice
      wellFormed site.first.serial
      (result.edgeMap_fiber_first) splice targetEndLower with
    ⟨sourceEnd, maps_eq⟩
  exact ⟨sourceEnd, maps_eq.trans result.edgeMap_first_lower⟩

private theorem exists_source_bottomEnd_preimage_secondReplacement
    (wellFormed : source.WellFormed)
    (targetEnd : result.target.IsBottomEnd result.secondReplacement) :
    ∃ sourceEnd : source.incidence.BottomEnd,
      result.edgeMap sourceEnd.1 = result.secondReplacement := by
  have targetEndLower : result.target.IsBottomEnd
      (result.edgeMap site.second.lower) := by
    rw [result.edgeMap_second_lower]
    exact targetEnd
  have splice : OSpliceEdgeForms
      (source.incidence.edgeForm site.second.lower)
      (source.incidence.edgeForm site.second.upper)
      (result.target.edgeForm (result.edgeMap site.second.lower)) := by
    simpa only [result.edgeMap_second_lower] using result.secondReplacementForm
  rcases result.exists_source_bottomEnd_preimage_edgeMap_lower_of_splice
      wellFormed site.second.serial
      (result.edgeMap_fiber_second) splice targetEndLower with
    ⟨sourceEnd, maps_eq⟩
  exact ⟨sourceEnd, maps_eq.trans result.edgeMap_second_lower⟩

private def bottomEndMap (wellFormed : source.WellFormed)
    (endEdge : source.incidence.BottomEnd) :
    result.target.BottomEnd where
  val := result.edgeMap endEdge.1
  property := by
    by_cases edgeRetained : endEdge.1 ∉ site.removedEdges
    · exact result.target_isBottomEnd_of_retained_source
        endEdge edgeRetained
    · have edgeRemoved : endEdge.1 ∈ site.removedEdges := by
        simpa only [not_not] using edgeRetained
      rw [site.mem_removedEdges_iff endEdge.1] at edgeRemoved
      rcases edgeRemoved with h | h | h | h
      · rw [h]
        have maps_eq : result.edgeMap site.first.upper =
            result.edgeMap site.first.lower :=
          result.edgeMap_first_upper.trans result.edgeMap_first_lower.symm
        have splice : OSpliceEdgeForms
            (source.incidence.edgeForm site.first.lower)
            (source.incidence.edgeForm site.first.upper)
            (result.target.edgeForm
              (result.edgeMap site.first.lower)) := by
          simpa only [result.edgeMap_first_lower] using
            result.firstReplacementForm
        exact result.target_isBottomEnd_edgeMap_lower_of_splice
          wellFormed site.first.serial maps_eq splice (h ▸ endEdge.2)
      · exact False.elim
          (wellFormed.linePathWellFormed
            |>.not_edgeAtAtomOnSide_top_of_bottomEnd (h ▸ endEdge.2)
              result.firstReplacementForm.second_ne_emptyEnd site.atom
              site.first.serial.2.1)
      · rw [h]
        have maps_eq : result.edgeMap site.second.upper =
            result.edgeMap site.second.lower :=
          result.edgeMap_second_upper.trans result.edgeMap_second_lower.symm
        have splice : OSpliceEdgeForms
            (source.incidence.edgeForm site.second.lower)
            (source.incidence.edgeForm site.second.upper)
            (result.target.edgeForm
              (result.edgeMap site.second.lower)) := by
          simpa only [result.edgeMap_second_lower] using
            result.secondReplacementForm
        exact result.target_isBottomEnd_edgeMap_lower_of_splice
          wellFormed site.second.serial maps_eq splice (h ▸ endEdge.2)
      · exact False.elim
          (wellFormed.linePathWellFormed
            |>.not_edgeAtAtomOnSide_top_of_bottomEnd (h ▸ endEdge.2)
              result.secondReplacementForm.second_ne_emptyEnd site.atom
              site.second.serial.2.1)

@[simp] private theorem bottomEndMap_edge
    (endEdge : source.incidence.BottomEnd) :
    (result.bottomEndMap sourceWellFormed endEdge).1 =
      result.edgeMap endEdge.1 :=
  rfl

private theorem bottomEndMap_injective :
    Function.Injective (result.bottomEndMap sourceWellFormed) := by
  intro first second maps_eq
  have edgeMaps_eq : result.edgeMap first.1 = result.edgeMap second.1 :=
    congrArg Subtype.val maps_eq
  have sourceLines_eq : source.incidence.lineOfEdge first.1 =
      source.incidence.lineOfEdge second.1 := by
    apply result.lineEquiv.injective
    calc
      result.lineEquiv (source.incidence.lineOfEdge first.1) =
          result.target.lineOfEdge (result.edgeMap first.1) :=
        (result.lineOfEdge_map first.1).symm
      _ = result.target.lineOfEdge (result.edgeMap second.1) :=
        congrArg result.target.lineOfEdge edgeMaps_eq
      _ = result.lineEquiv (source.incidence.lineOfEdge second.1) :=
        result.lineOfEdge_map second.1
  calc
    first = sourceWellFormed.lineEndWellFormed.bottomEndOf
        (source.incidence.lineOfEdge first.1) :=
      (sourceWellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge first).symm
    _ = sourceWellFormed.lineEndWellFormed.bottomEndOf
        (source.incidence.lineOfEdge second.1) :=
      congrArg sourceWellFormed.lineEndWellFormed.bottomEndOf sourceLines_eq
    _ = second :=
      sourceWellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge second

private theorem bottomEndMap_surjective :
    Function.Surjective (result.bottomEndMap sourceWellFormed) := by
  intro targetEnd
  rcases result.edgeMap_surjective targetEnd.1 with
    ⟨sourceEdge, sourceMap⟩
  have targetAtMap :
      result.target.IsBottomEnd (result.edgeMap sourceEdge) := by
    rw [sourceMap]
    exact targetEnd.2
  by_cases edgeRetained : sourceEdge ∉ site.removedEdges
  · let sourceEnd : source.incidence.BottomEnd :=
      ⟨sourceEdge,
        result.source_isBottomEnd_of_retained_target
          edgeRetained targetAtMap⟩
    refine ⟨sourceEnd, Subtype.ext ?_⟩
    exact sourceMap
  · have edgeRemoved : sourceEdge ∈ site.removedEdges := by
      simpa only [not_not] using edgeRetained
    rw [site.mem_removedEdges_iff sourceEdge] at edgeRemoved
    rcases edgeRemoved with h | h | h | h
    · have replacement_eq_target : result.firstReplacement = targetEnd.1 :=
        result.edgeMap_first_lower.symm.trans (h ▸ sourceMap)
      have replacementEnd :
          result.target.IsBottomEnd result.firstReplacement :=
        replacement_eq_target.symm ▸ targetEnd.2
      rcases result.exists_source_bottomEnd_preimage_firstReplacement
          sourceWellFormed replacementEnd with ⟨sourceEnd, maps_eq⟩
      refine ⟨sourceEnd, Subtype.ext ?_⟩
      exact maps_eq.trans replacement_eq_target
    · have replacement_eq_target : result.firstReplacement = targetEnd.1 :=
        result.edgeMap_first_upper.symm.trans (h ▸ sourceMap)
      have replacementEnd :
          result.target.IsBottomEnd result.firstReplacement :=
        replacement_eq_target.symm ▸ targetEnd.2
      rcases result.exists_source_bottomEnd_preimage_firstReplacement
          sourceWellFormed replacementEnd with ⟨sourceEnd, maps_eq⟩
      refine ⟨sourceEnd, Subtype.ext ?_⟩
      exact maps_eq.trans replacement_eq_target
    · have replacement_eq_target : result.secondReplacement = targetEnd.1 :=
        result.edgeMap_second_lower.symm.trans (h ▸ sourceMap)
      have replacementEnd :
          result.target.IsBottomEnd result.secondReplacement :=
        replacement_eq_target.symm ▸ targetEnd.2
      rcases result.exists_source_bottomEnd_preimage_secondReplacement
          sourceWellFormed replacementEnd with ⟨sourceEnd, maps_eq⟩
      refine ⟨sourceEnd, Subtype.ext ?_⟩
      exact maps_eq.trans replacement_eq_target
    · have replacement_eq_target : result.secondReplacement = targetEnd.1 :=
        result.edgeMap_second_upper.symm.trans (h ▸ sourceMap)
      have replacementEnd :
          result.target.IsBottomEnd result.secondReplacement :=
        replacement_eq_target.symm ▸ targetEnd.2
      rcases result.exists_source_bottomEnd_preimage_secondReplacement
          sourceWellFormed replacementEnd with ⟨sourceEnd, maps_eq⟩
      refine ⟨sourceEnd, Subtype.ext ?_⟩
      exact maps_eq.trans replacement_eq_target

private def bottomEndEquiv :
    source.incidence.BottomEnd ≃ result.target.BottomEnd :=
  Equiv.ofBijective (result.bottomEndMap sourceWellFormed)
    ⟨result.bottomEndMap_injective sourceWellFormed,
      result.bottomEndMap_surjective sourceWellFormed⟩

@[simp] private theorem bottomEndEquiv_edge
    (endEdge : source.incidence.BottomEnd) :
    (result.bottomEndEquiv sourceWellFormed endEdge).1 =
      result.edgeMap endEdge.1 :=
  rfl

private theorem target_isTopEnd_of_retained_source
    (endEdge : source.incidence.TopEnd)
    (edgeRetained : endEdge.1 ∉ site.removedEdges) :
    result.target.IsTopEnd (result.edgeMap endEdge.1) := by
  rcases (source.incidence.isTopEnd_iff endEdge.1).mp endEdge.2 with
    ⟨sourceEnd, sourceEmpty | ⟨port, portMem, portSide⟩⟩
  · have targetForm := result.survivingEdgeForm_map
        ⟨endEdge.1, edgeRetained⟩
    have targetEmpty : result.target.edgeForm (result.edgeMap endEdge.1) =
        .emptyEnd := targetForm.trans sourceEmpty
    exact result.target.isTopEnd_of_emptyEnd targetEmpty
  · have portEdge : source.incidence.portEdge port = endEdge.1 :=
      (source.incidence.mem_portsOfEdge endEdge.1 port).mp portMem
    have portRetained : source.incidence.portAtom port ≠ site.atom :=
      port_retained_of_edge_retained (site := site) (by
        simpa only [portEdge] using edgeRetained)
    let retainedPort : RetainedODeletionPort site := ⟨port, portRetained⟩
    have targetForm := result.survivingEdgeForm_map
      ⟨endEdge.1, edgeRetained⟩
    rw [result.target.isTopEnd_iff]
    refine ⟨?_, Or.inr ⟨result.portEquiv retainedPort, ?_, ?_⟩⟩
    · simpa [targetForm] using sourceEnd
    · rw [result.target.mem_portsOfEdge]
      rw [result.portEdge_map retainedPort, portEdge]
    · exact result.portSide_map retainedPort |>.trans portSide

private theorem target_isTopEnd_edgeMap_upper_of_splice
    {lower upper : source.incidence.Edge}
    (wellFormed : source.WellFormed)
    (serial : source.incidence.SerialAt site.atom lower upper)
    (maps_eq : result.edgeMap lower = result.edgeMap upper)
    (splice : OSpliceEdgeForms
      (source.incidence.edgeForm lower)
      (source.incidence.edgeForm upper)
      (result.target.edgeForm (result.edgeMap upper)))
    (sourceEnd : source.incidence.IsTopEnd upper) :
    result.target.IsTopEnd (result.edgeMap upper) := by
  rcases splice.exact_cases with
    bondBond | bondFree | freeBond | freeFree
  · have sourceNotEnd : ¬ source.incidence.IsTopEnd upper := by
      rw [source.incidence.isTopEnd_iff]
      simp [bondBond.2.1]
    exact False.elim (sourceNotEnd sourceEnd)
  · let orientation : source.incidence.BondOrientationWellFormed :=
      wellFormed.bondOrientation
    let sourcePort : source.incidence.Port :=
      orientation.portOnSide
        (⟨lower, bondFree.1⟩ : source.incidence.BondEdge) .top
    have sourcePortRetained :
        source.incidence.portAtom sourcePort ≠ site.atom :=
      top_port_retained_of_bond_bottom_incidence (site := site)
        wellFormed bondFree.1 serial.1
    let retainedPort : RetainedODeletionPort site :=
      ⟨sourcePort, sourcePortRetained⟩
    rw [result.target.isTopEnd_iff]
    refine ⟨?_, Or.inr ⟨result.portEquiv retainedPort, ?_, ?_⟩⟩
    · simp [bondFree.2.2]
    · rw [result.target.mem_portsOfEdge]
      calc
        result.target.portEdge (result.portEquiv retainedPort) =
            result.edgeMap (source.incidence.portEdge sourcePort) :=
          result.portEdge_map retainedPort
        _ = result.edgeMap lower := by
          rw [orientation.portEdge_portOnSide]
        _ = result.edgeMap upper := maps_eq
    · calc
        result.target.portSide (result.portEquiv retainedPort) =
            source.incidence.portSide sourcePort :=
          result.portSide_map retainedPort
        _ = .top := orientation.portSide_portOnSide
          ⟨lower, bondFree.1⟩ .top
  · have sourceNotEnd : ¬ source.incidence.IsTopEnd upper := by
      rw [source.incidence.isTopEnd_iff]
      simp [freeBond.2.1]
    exact False.elim (sourceNotEnd sourceEnd)
  · exact result.target.isTopEnd_of_emptyEnd freeFree.2.2

private theorem source_isTopEnd_of_retained_target
    {edge : source.incidence.Edge}
    (edgeRetained : edge ∉ site.removedEdges)
    (targetEnd : result.target.IsTopEnd (result.edgeMap edge)) :
    source.incidence.IsTopEnd edge := by
  have formMap := result.survivingEdgeForm_map ⟨edge, edgeRetained⟩
  rcases (result.target.isTopEnd_iff (result.edgeMap edge)).mp targetEnd with
    ⟨targetEndForm, targetEmpty | ⟨targetPort, targetPortMem,
      targetPortSide⟩⟩
  · have sourceEmpty : source.incidence.edgeForm edge = .emptyEnd :=
      formMap.symm.trans targetEmpty
    exact source.incidence.isTopEnd_of_emptyEnd sourceEmpty
  · let retainedPort := result.portEquiv.symm targetPort
    have targetPort_eq : result.portEquiv retainedPort = targetPort :=
      result.portEquiv.apply_symm_apply targetPort
    have targetPortEdge :
        result.target.portEdge targetPort = result.edgeMap edge :=
      (result.target.mem_portsOfEdge (result.edgeMap edge) targetPort).mp
        targetPortMem
    have sourcePortEdge :
        source.incidence.portEdge retainedPort.1 = edge := by
      apply (result.edgeMap_eq_of_retained_left edgeRetained (by
        calc
          result.edgeMap edge = result.target.portEdge targetPort :=
            targetPortEdge.symm
          _ = result.target.portEdge (result.portEquiv retainedPort) := by
            rw [targetPort_eq]
          _ = result.edgeMap
              (source.incidence.portEdge retainedPort.1) :=
            result.portEdge_map retainedPort)).symm
    have sourcePortSide :
        source.incidence.portSide retainedPort.1 = .top := by
      calc
        source.incidence.portSide retainedPort.1 =
            result.target.portSide (result.portEquiv retainedPort) :=
          (result.portSide_map retainedPort).symm
        _ = result.target.portSide targetPort := by rw [targetPort_eq]
        _ = .top := targetPortSide
    have targetForms :=
      (result.target.mem_endEdges (result.edgeMap edge)).mp targetEndForm
    have sourceForms :
        source.incidence.edgeForm edge = .nonemptyEnd .free ∨
          source.incidence.edgeForm edge = .nonemptyEnd .fixed ∨
          source.incidence.edgeForm edge = .emptyEnd := by
      simpa only [formMap] using targetForms
    rw [source.incidence.isTopEnd_iff]
    refine ⟨(source.incidence.mem_endEdges edge).mpr sourceForms,
      Or.inr ⟨retainedPort.1, ?_, sourcePortSide⟩⟩
    rw [source.incidence.mem_portsOfEdge]
    exact sourcePortEdge

private theorem source_isTopEnd_of_free_top_incidence
    {edge : source.incidence.Edge} {atom : source.incidence.Atom}
    (edgeFree : source.incidence.edgeForm edge = .nonemptyEnd .free)
    (incidence : source.incidence.EdgeAtAtomOnSide atom .top edge) :
    source.incidence.IsTopEnd edge := by
  rcases (source.incidence.edgeAtAtomOnSide_iff atom .top edge).mp incidence with
    ⟨port, _, portSide, portEdge⟩
  rw [source.incidence.isTopEnd_iff]
  refine ⟨by simp [edgeFree], Or.inr ⟨port, ?_, portSide⟩⟩
  rw [source.incidence.mem_portsOfEdge]
  exact portEdge

private theorem edgeMap_fiber_first_upper
    (edge : source.incidence.Edge)
    (maps_eq : result.edgeMap edge = result.edgeMap site.first.upper) :
    edge = site.first.lower ∨ edge = site.first.upper := by
  apply result.edgeMap_fiber_first
  exact maps_eq.trans
    (result.edgeMap_first_upper.trans result.edgeMap_first_lower.symm)

private theorem edgeMap_fiber_second_upper
    (edge : source.incidence.Edge)
    (maps_eq : result.edgeMap edge = result.edgeMap site.second.upper) :
    edge = site.second.lower ∨ edge = site.second.upper := by
  apply result.edgeMap_fiber_second
  exact maps_eq.trans
    (result.edgeMap_second_upper.trans result.edgeMap_second_lower.symm)

private theorem exists_source_topEnd_preimage_edgeMap_upper_of_splice
    {lower upper : source.incidence.Edge}
    (wellFormed : source.WellFormed)
    (serial : source.incidence.SerialAt site.atom lower upper)
    (fiber : ∀ edge, result.edgeMap edge = result.edgeMap upper →
      edge = lower ∨ edge = upper)
    (splice : OSpliceEdgeForms
      (source.incidence.edgeForm lower)
      (source.incidence.edgeForm upper)
      (result.target.edgeForm (result.edgeMap upper)))
    (targetEnd : result.target.IsTopEnd (result.edgeMap upper)) :
    ∃ sourceEnd : source.incidence.TopEnd,
      result.edgeMap sourceEnd.1 = result.edgeMap upper := by
  rcases splice.exact_cases with
    bondBond | bondFree | freeBond | freeFree
  · have targetNotEnd :
        ¬ result.target.IsTopEnd (result.edgeMap upper) := by
      rw [result.target.isTopEnd_iff]
      simp [bondBond.2.2]
    exact False.elim (targetNotEnd targetEnd)
  · exact ⟨⟨upper,
        source_isTopEnd_of_free_top_incidence
          bondFree.2.1 serial.2.1⟩, rfl⟩
  · rcases (result.target.isTopEnd_iff
        (result.edgeMap upper)).mp targetEnd with
      ⟨_, targetEmpty | ⟨targetPort, targetPortMem, targetPortSide⟩⟩
    · simp [freeBond.2.2] at targetEmpty
    · let retainedPort := result.portEquiv.symm targetPort
      have targetPort_eq : result.portEquiv retainedPort = targetPort :=
        result.portEquiv.apply_symm_apply targetPort
      have sourcePortSide :
          source.incidence.portSide retainedPort.1 = .top := by
        calc
          source.incidence.portSide retainedPort.1 =
              result.target.portSide (result.portEquiv retainedPort) :=
            (result.portSide_map retainedPort).symm
          _ = result.target.portSide targetPort := by rw [targetPort_eq]
          _ = .top := targetPortSide
      have targetPortEdge :
          result.target.portEdge targetPort = result.edgeMap upper :=
        (result.target.mem_portsOfEdge (result.edgeMap upper) targetPort).mp
          targetPortMem
      have sourcePortMap :
          result.edgeMap (source.incidence.portEdge retainedPort.1) =
            result.edgeMap upper := by
        calc
          result.edgeMap (source.incidence.portEdge retainedPort.1) =
              result.target.portEdge (result.portEquiv retainedPort) :=
            (result.portEdge_map retainedPort).symm
          _ = result.target.portEdge targetPort := by rw [targetPort_eq]
          _ = result.edgeMap upper := targetPortEdge
      have sourceIncidence : source.incidence.EdgeAtAtomOnSide
          (source.incidence.portAtom retainedPort.1) .top
          (source.incidence.portEdge retainedPort.1) := by
        rw [source.incidence.edgeAtAtomOnSide_iff]
        exact ⟨retainedPort.1, rfl, sourcePortSide, rfl⟩
      rcases fiber (source.incidence.portEdge retainedPort.1) sourcePortMap with
        sourceEdge_eq | sourceEdge_eq
      · have sourceLowerTop : source.incidence.IsTopEnd lower :=
          source_isTopEnd_of_free_top_incidence
            freeBond.1 (sourceEdge_eq ▸ sourceIncidence)
        exact False.elim
          (wellFormed.linePathWellFormed
            |>.not_edgeAtAtomOnSide_bottom_of_topEnd sourceLowerTop
              (by simp [freeBond.1]) site.atom serial.1)
      · have atom_eq := wellFormed.linePathWellFormed
            |>.eq_atom_of_edgeAtAtomOnSide
              (sourceEdge_eq ▸ sourceIncidence) serial.2.1
        exact False.elim (retainedPort.2 atom_eq)
  · exact ⟨⟨upper,
        source_isTopEnd_of_free_top_incidence
          freeFree.2.1 serial.2.1⟩, rfl⟩

private theorem exists_source_topEnd_preimage_firstReplacement
    (wellFormed : source.WellFormed)
    (targetEnd : result.target.IsTopEnd result.firstReplacement) :
    ∃ sourceEnd : source.incidence.TopEnd,
      result.edgeMap sourceEnd.1 = result.firstReplacement := by
  have targetEndUpper : result.target.IsTopEnd
      (result.edgeMap site.first.upper) := by
    rw [result.edgeMap_first_upper]
    exact targetEnd
  have splice : OSpliceEdgeForms
      (source.incidence.edgeForm site.first.lower)
      (source.incidence.edgeForm site.first.upper)
      (result.target.edgeForm (result.edgeMap site.first.upper)) := by
    simpa only [result.edgeMap_first_upper] using result.firstReplacementForm
  rcases result.exists_source_topEnd_preimage_edgeMap_upper_of_splice
      wellFormed site.first.serial
      (result.edgeMap_fiber_first_upper) splice targetEndUpper with
    ⟨sourceEnd, maps_eq⟩
  exact ⟨sourceEnd, maps_eq.trans result.edgeMap_first_upper⟩

private theorem exists_source_topEnd_preimage_secondReplacement
    (wellFormed : source.WellFormed)
    (targetEnd : result.target.IsTopEnd result.secondReplacement) :
    ∃ sourceEnd : source.incidence.TopEnd,
      result.edgeMap sourceEnd.1 = result.secondReplacement := by
  have targetEndUpper : result.target.IsTopEnd
      (result.edgeMap site.second.upper) := by
    rw [result.edgeMap_second_upper]
    exact targetEnd
  have splice : OSpliceEdgeForms
      (source.incidence.edgeForm site.second.lower)
      (source.incidence.edgeForm site.second.upper)
      (result.target.edgeForm (result.edgeMap site.second.upper)) := by
    simpa only [result.edgeMap_second_upper] using result.secondReplacementForm
  rcases result.exists_source_topEnd_preimage_edgeMap_upper_of_splice
      wellFormed site.second.serial
      (result.edgeMap_fiber_second_upper) splice targetEndUpper with
    ⟨sourceEnd, maps_eq⟩
  exact ⟨sourceEnd, maps_eq.trans result.edgeMap_second_upper⟩

private def topEndMap (wellFormed : source.WellFormed)
    (endEdge : source.incidence.TopEnd) :
    result.target.TopEnd where
  val := result.edgeMap endEdge.1
  property := by
    by_cases edgeRetained : endEdge.1 ∉ site.removedEdges
    · exact result.target_isTopEnd_of_retained_source
        endEdge edgeRetained
    · have edgeRemoved : endEdge.1 ∈ site.removedEdges := by
        simpa only [not_not] using edgeRetained
      rw [site.mem_removedEdges_iff endEdge.1] at edgeRemoved
      rcases edgeRemoved with h | h | h | h
      · exact False.elim
          (wellFormed.linePathWellFormed
            |>.not_edgeAtAtomOnSide_bottom_of_topEnd (h ▸ endEdge.2)
              result.firstReplacementForm.first_ne_emptyEnd site.atom
              site.first.serial.1)
      · rw [h]
        have maps_eq : result.edgeMap site.first.lower =
            result.edgeMap site.first.upper :=
          result.edgeMap_first_lower.trans result.edgeMap_first_upper.symm
        have splice : OSpliceEdgeForms
            (source.incidence.edgeForm site.first.lower)
            (source.incidence.edgeForm site.first.upper)
            (result.target.edgeForm
              (result.edgeMap site.first.upper)) := by
          simpa only [result.edgeMap_first_upper] using
            result.firstReplacementForm
        exact result.target_isTopEnd_edgeMap_upper_of_splice
          wellFormed site.first.serial maps_eq splice (h ▸ endEdge.2)
      · exact False.elim
          (wellFormed.linePathWellFormed
            |>.not_edgeAtAtomOnSide_bottom_of_topEnd (h ▸ endEdge.2)
              result.secondReplacementForm.first_ne_emptyEnd site.atom
              site.second.serial.1)
      · rw [h]
        have maps_eq : result.edgeMap site.second.lower =
            result.edgeMap site.second.upper :=
          result.edgeMap_second_lower.trans result.edgeMap_second_upper.symm
        have splice : OSpliceEdgeForms
            (source.incidence.edgeForm site.second.lower)
            (source.incidence.edgeForm site.second.upper)
            (result.target.edgeForm
              (result.edgeMap site.second.upper)) := by
          simpa only [result.edgeMap_second_upper] using
            result.secondReplacementForm
        exact result.target_isTopEnd_edgeMap_upper_of_splice
          wellFormed site.second.serial maps_eq splice (h ▸ endEdge.2)

@[simp] private theorem topEndMap_edge
    (endEdge : source.incidence.TopEnd) :
    (result.topEndMap sourceWellFormed endEdge).1 =
      result.edgeMap endEdge.1 :=
  rfl

private theorem topEndMap_injective :
    Function.Injective (result.topEndMap sourceWellFormed) := by
  intro first second maps_eq
  have edgeMaps_eq : result.edgeMap first.1 = result.edgeMap second.1 :=
    congrArg Subtype.val maps_eq
  have sourceLines_eq : source.incidence.lineOfEdge first.1 =
      source.incidence.lineOfEdge second.1 := by
    apply result.lineEquiv.injective
    calc
      result.lineEquiv (source.incidence.lineOfEdge first.1) =
          result.target.lineOfEdge (result.edgeMap first.1) :=
        (result.lineOfEdge_map first.1).symm
      _ = result.target.lineOfEdge (result.edgeMap second.1) :=
        congrArg result.target.lineOfEdge edgeMaps_eq
      _ = result.lineEquiv (source.incidence.lineOfEdge second.1) :=
        result.lineOfEdge_map second.1
  calc
    first = sourceWellFormed.lineEndWellFormed.topEndOf
        (source.incidence.lineOfEdge first.1) :=
      (sourceWellFormed.lineEndWellFormed.topEndOf_lineOfEdge first).symm
    _ = sourceWellFormed.lineEndWellFormed.topEndOf
        (source.incidence.lineOfEdge second.1) :=
      congrArg sourceWellFormed.lineEndWellFormed.topEndOf sourceLines_eq
    _ = second :=
      sourceWellFormed.lineEndWellFormed.topEndOf_lineOfEdge second

private theorem topEndMap_surjective :
    Function.Surjective (result.topEndMap sourceWellFormed) := by
  intro targetEnd
  rcases result.edgeMap_surjective targetEnd.1 with
    ⟨sourceEdge, sourceMap⟩
  have targetAtMap :
      result.target.IsTopEnd (result.edgeMap sourceEdge) := by
    rw [sourceMap]
    exact targetEnd.2
  by_cases edgeRetained : sourceEdge ∉ site.removedEdges
  · let sourceEnd : source.incidence.TopEnd :=
      ⟨sourceEdge,
        result.source_isTopEnd_of_retained_target
          edgeRetained targetAtMap⟩
    refine ⟨sourceEnd, Subtype.ext ?_⟩
    exact sourceMap
  · have edgeRemoved : sourceEdge ∈ site.removedEdges := by
      simpa only [not_not] using edgeRetained
    rw [site.mem_removedEdges_iff sourceEdge] at edgeRemoved
    rcases edgeRemoved with h | h | h | h
    · have replacement_eq_target : result.firstReplacement = targetEnd.1 :=
        result.edgeMap_first_lower.symm.trans (h ▸ sourceMap)
      have replacementEnd :
          result.target.IsTopEnd result.firstReplacement :=
        replacement_eq_target.symm ▸ targetEnd.2
      rcases result.exists_source_topEnd_preimage_firstReplacement
          sourceWellFormed replacementEnd with ⟨sourceEnd, maps_eq⟩
      refine ⟨sourceEnd, Subtype.ext ?_⟩
      exact maps_eq.trans replacement_eq_target
    · have replacement_eq_target : result.firstReplacement = targetEnd.1 :=
        result.edgeMap_first_upper.symm.trans (h ▸ sourceMap)
      have replacementEnd :
          result.target.IsTopEnd result.firstReplacement :=
        replacement_eq_target.symm ▸ targetEnd.2
      rcases result.exists_source_topEnd_preimage_firstReplacement
          sourceWellFormed replacementEnd with ⟨sourceEnd, maps_eq⟩
      refine ⟨sourceEnd, Subtype.ext ?_⟩
      exact maps_eq.trans replacement_eq_target
    · have replacement_eq_target : result.secondReplacement = targetEnd.1 :=
        result.edgeMap_second_lower.symm.trans (h ▸ sourceMap)
      have replacementEnd :
          result.target.IsTopEnd result.secondReplacement :=
        replacement_eq_target.symm ▸ targetEnd.2
      rcases result.exists_source_topEnd_preimage_secondReplacement
          sourceWellFormed replacementEnd with ⟨sourceEnd, maps_eq⟩
      refine ⟨sourceEnd, Subtype.ext ?_⟩
      exact maps_eq.trans replacement_eq_target
    · have replacement_eq_target : result.secondReplacement = targetEnd.1 :=
        result.edgeMap_second_upper.symm.trans (h ▸ sourceMap)
      have replacementEnd :
          result.target.IsTopEnd result.secondReplacement :=
        replacement_eq_target.symm ▸ targetEnd.2
      rcases result.exists_source_topEnd_preimage_secondReplacement
          sourceWellFormed replacementEnd with ⟨sourceEnd, maps_eq⟩
      refine ⟨sourceEnd, Subtype.ext ?_⟩
      exact maps_eq.trans replacement_eq_target

private def topEndEquiv :
    source.incidence.TopEnd ≃ result.target.TopEnd :=
  Equiv.ofBijective (result.topEndMap sourceWellFormed)
    ⟨result.topEndMap_injective sourceWellFormed,
      result.topEndMap_surjective sourceWellFormed⟩

@[simp] private theorem topEndEquiv_edge
    (endEdge : source.incidence.TopEnd) :
    (result.topEndEquiv sourceWellFormed endEdge).1 =
      result.edgeMap endEdge.1 :=
  rfl

/-- Source well-formedness supplies exact endpoint transport for every raw
O-deletion-at-site surgery package. -/
noncomputable def endTransportOfWellFormed : result.EndTransport where
  bottomEndEquiv := result.bottomEndEquiv sourceWellFormed
  bottomEndEquiv_edge := result.bottomEndEquiv_edge sourceWellFormed
  topEndEquiv := result.topEndEquiv sourceWellFormed
  topEndEquiv_edge := result.topEndEquiv_edge sourceWellFormed

end ODeletionRawIncidenceAtSiteResult

/-- Splice admissibility and source well-formedness determine endpoint
transport for the canonical raw O-deletion at a site. -/
noncomputable def canonicalODeletionEndTransportAtSiteOfAdmissible
    (source : MoleculeData) (site : ODeletionSite source.incidence)
    (sourceWellFormed : source.WellFormed)
    (admissible : site.SpliceAdmissible) :
    (canonicalODeletionRawIncidenceAtSiteResultOfAdmissible site admissible)
      |>.EndTransport :=
  (canonicalODeletionRawIncidenceAtSiteResultOfAdmissible site admissible)
    |>.endTransportOfWellFormed sourceWellFormed

end


end Boltzmann.Molecule
