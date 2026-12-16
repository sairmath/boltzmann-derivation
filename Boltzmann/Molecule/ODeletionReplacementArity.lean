module

public import Boltzmann.Molecule.ODeletionRawIncidenceConstruction

/-!
# Edge arities for a canonical raw O-deletion target

This module proves the three edge-local clauses of target line-path
well-formedness.  It assumes only a source `LinePathWellFormed` certificate
and the exact raw surgery package.  In particular, it does not assume target
well-formedness.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletionRawIncidenceAtSiteResult

variable {source : RawIncidence} {site : ODeletionSite source}
  (raw : ODeletionRawIncidenceAtSiteResult source site)

/-! ## Unchanged edge fibers -/

private theorem portAtom_ne_site_of_edge_not_removed
    (edge : RetainedODeletionEdge site) {port : source.Port}
    (hport : source.portEdge port = edge.1) :
    source.portAtom port ≠ site.atom := by
  intro hatom
  apply edge.2
  apply site.edgeAtAtom_mem_removedEdges
  apply (source.edgeAtAtomOnSide_iff site.atom
    (source.portSide port) edge.1).mpr
  exact ⟨port, hatom, rfl, hport⟩

private def portsOfRetainedEdgeEquiv
    (edge : RetainedODeletionEdge site) :
    {port // port ∈ source.portsOfEdge edge.1} ≃
      {port // port ∈ raw.target.portsOfEdge (raw.edgeMap edge.1)} where
  toFun port := by
    have hportEdge := (source.mem_portsOfEdge edge.1 port.1).mp port.2
    let retainedPort : RetainedODeletionPort site :=
      ⟨port.1, portAtom_ne_site_of_edge_not_removed edge hportEdge⟩
    refine ⟨raw.portEquiv retainedPort, ?_⟩
    apply (raw.target.mem_portsOfEdge (raw.edgeMap edge.1) _).mpr
    exact (raw.portEdge_map retainedPort).trans
      (congrArg raw.edgeMap hportEdge)
  invFun port := by
    let retainedPort : RetainedODeletionPort site := raw.portEquiv.symm port.1
    have hname : raw.portEquiv retainedPort = port.1 :=
      raw.portEquiv.apply_symm_apply port.1
    have hmap : raw.edgeMap (source.portEdge retainedPort.1) =
        raw.edgeMap edge.1 := by
      calc
        raw.edgeMap (source.portEdge retainedPort.1) =
            raw.target.portEdge (raw.portEquiv retainedPort) :=
          (raw.portEdge_map retainedPort).symm
        _ = raw.target.portEdge port.1 := by rw [hname]
        _ = raw.edgeMap edge.1 :=
          (raw.target.mem_portsOfEdge (raw.edgeMap edge.1) port.1).mp
            port.2
    have hedge : source.portEdge retainedPort.1 = edge.1 := by
      rcases (raw.edgeMap_eq_iff _ _).mp hmap with heq | hfirst | hsecond
      · exact heq
      · exfalso
        apply edge.2
        rcases (show edge.1 = site.first.lower ∨
            edge.1 = site.first.upper by
          simpa [OStrandAt.edges] using hfirst.2) with h | h
        · exact (site.mem_removedEdges_iff edge.1).mpr (Or.inl h)
        · exact (site.mem_removedEdges_iff edge.1).mpr
            (Or.inr (Or.inl h))
      · exfalso
        apply edge.2
        rcases (show edge.1 = site.second.lower ∨
            edge.1 = site.second.upper by
          simpa [OStrandAt.edges] using hsecond.2) with h | h
        · exact (site.mem_removedEdges_iff edge.1).mpr
            (Or.inr (Or.inr (Or.inl h)))
        · exact (site.mem_removedEdges_iff edge.1).mpr
            (Or.inr (Or.inr (Or.inr h)))
    exact ⟨retainedPort.1,
      (source.mem_portsOfEdge edge.1 retainedPort.1).mpr hedge⟩
  left_inv port := by
    apply Subtype.ext
    change (raw.portEquiv.symm (raw.portEquiv _)).1 = port.1
    simp
  right_inv port := by
    apply Subtype.ext
    exact raw.portEquiv.apply_symm_apply port.1

private def portsOfRetainedEdgeOnSideEquiv
    (edge : RetainedODeletionEdge site) (side : Side) :
    {port // port ∈ source.portsOfEdgeOnSide edge.1 side} ≃
      {port // port ∈
        raw.target.portsOfEdgeOnSide (raw.edgeMap edge.1) side} where
  toFun port := by
    have hsource :=
      (source.mem_portsOfEdgeOnSide edge.1 side port.1).mp port.2
    let retainedPort : RetainedODeletionPort site :=
      ⟨port.1, portAtom_ne_site_of_edge_not_removed edge hsource.1⟩
    refine ⟨raw.portEquiv retainedPort, ?_⟩
    apply (raw.target.mem_portsOfEdgeOnSide (raw.edgeMap edge.1) side _).mpr
    exact ⟨(raw.portEdge_map retainedPort).trans
        (congrArg raw.edgeMap hsource.1),
      (raw.portSide_map retainedPort).trans hsource.2⟩
  invFun port := by
    let retainedPort : RetainedODeletionPort site := raw.portEquiv.symm port.1
    have hname : raw.portEquiv retainedPort = port.1 :=
      raw.portEquiv.apply_symm_apply port.1
    have htarget :=
      (raw.target.mem_portsOfEdgeOnSide (raw.edgeMap edge.1) side port.1).mp
        port.2
    have hmap : raw.edgeMap (source.portEdge retainedPort.1) =
        raw.edgeMap edge.1 := by
      calc
        raw.edgeMap (source.portEdge retainedPort.1) =
            raw.target.portEdge (raw.portEquiv retainedPort) :=
          (raw.portEdge_map retainedPort).symm
        _ = raw.target.portEdge port.1 := by rw [hname]
        _ = raw.edgeMap edge.1 := htarget.1
    have hedge : source.portEdge retainedPort.1 = edge.1 := by
      rcases (raw.edgeMap_eq_iff _ _).mp hmap with heq | hfirst | hsecond
      · exact heq
      · exfalso
        apply edge.2
        rcases (show edge.1 = site.first.lower ∨
            edge.1 = site.first.upper by
          simpa [OStrandAt.edges] using hfirst.2) with h | h
        · exact (site.mem_removedEdges_iff edge.1).mpr (Or.inl h)
        · exact (site.mem_removedEdges_iff edge.1).mpr
            (Or.inr (Or.inl h))
      · exfalso
        apply edge.2
        rcases (show edge.1 = site.second.lower ∨
            edge.1 = site.second.upper by
          simpa [OStrandAt.edges] using hsecond.2) with h | h
        · exact (site.mem_removedEdges_iff edge.1).mpr
            (Or.inr (Or.inr (Or.inl h)))
        · exact (site.mem_removedEdges_iff edge.1).mpr
            (Or.inr (Or.inr (Or.inr h)))
    refine ⟨retainedPort.1,
      (source.mem_portsOfEdgeOnSide edge.1 side retainedPort.1).mpr
        ⟨hedge, ?_⟩⟩
    calc
      source.portSide retainedPort.1 =
          raw.target.portSide (raw.portEquiv retainedPort) :=
        (raw.portSide_map retainedPort).symm
      _ = raw.target.portSide port.1 := by rw [hname]
      _ = side := htarget.2
  left_inv port := by
    apply Subtype.ext
    change (raw.portEquiv.symm (raw.portEquiv _)).1 = port.1
    simp
  right_inv port := by
    apply Subtype.ext
    exact raw.portEquiv.apply_symm_apply port.1

private theorem card_portsOfRetainedEdge
    (edge : RetainedODeletionEdge site) :
    (raw.target.portsOfEdge (raw.edgeMap edge.1)).card =
      (source.portsOfEdge edge.1).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (portsOfRetainedEdgeEquiv raw edge)).symm

private theorem card_portsOfRetainedEdgeOnSide
    (edge : RetainedODeletionEdge site) (side : Side) :
    (raw.target.portsOfEdgeOnSide (raw.edgeMap edge.1) side).card =
      (source.portsOfEdgeOnSide edge.1 side).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr
      (portsOfRetainedEdgeOnSideEquiv raw edge side)).symm

/-! ## One abstract replacement pair -/

private structure ReplacementPair where
  lower : source.Edge
  upper : source.Edge
  serial : source.SerialAt site.atom lower upper
  maps_eq : raw.edgeMap upper = raw.edgeMap lower
  fiber : ∀ edge,
    raw.edgeMap edge = raw.edgeMap lower ↔ edge = lower ∨ edge = upper
  splice : OSpliceEdgeForms
    (source.edgeForm lower) (source.edgeForm upper)
    (raw.target.edgeForm (raw.edgeMap lower))
  lower_not_top : ¬ (source.EdgeAtAtomOnSide site.atom .top lower)
  upper_not_bottom : ¬ (source.EdgeAtAtomOnSide site.atom .bottom upper)

private def firstPair : ReplacementPair raw where
  lower := site.first.lower
  upper := site.first.upper
  serial := site.first.serial
  maps_eq := raw.edgeMap_first_upper.trans raw.edgeMap_first_lower.symm
  fiber := by
    intro edge
    rw [raw.edgeMap_eq_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · simpa [OStrandAt.edges] using h.1
      · exact False.elim
          ((Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
            site.first.lower_mem_edges h.2)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl
          ⟨site.first.upper_mem_edges, site.first.lower_mem_edges⟩)
  splice := by
    simpa only [raw.edgeMap_first_lower] using raw.firstReplacementForm
  lower_not_top := by
    intro h
    rcases (site.top_edges site.first.lower).mp h with h | h
    · exact site.first_lower_ne_first_upper h
    · exact site.first_lower_ne_second_upper h
  upper_not_bottom := by
    intro h
    rcases (site.bottom_edges site.first.upper).mp h with h | h
    · exact site.first_lower_ne_first_upper h.symm
    · exact site.first_upper_ne_second_lower h

private def secondPair : ReplacementPair raw where
  lower := site.second.lower
  upper := site.second.upper
  serial := site.second.serial
  maps_eq := raw.edgeMap_second_upper.trans raw.edgeMap_second_lower.symm
  fiber := by
    intro edge
    rw [raw.edgeMap_eq_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact False.elim
          ((Finset.disjoint_left.mp site.firstEdges_disjoint_secondEdges)
            h.2 site.second.lower_mem_edges)
      · simpa [OStrandAt.edges] using h.1
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr
          ⟨site.second.upper_mem_edges, site.second.lower_mem_edges⟩)
  splice := by
    simpa only [raw.edgeMap_second_lower] using raw.secondReplacementForm
  lower_not_top := by
    intro h
    rcases (site.top_edges site.second.lower).mp h with h | h
    · exact site.first_upper_ne_second_lower h.symm
    · exact site.second_lower_ne_second_upper h
  upper_not_bottom := by
    intro h
    rcases (site.bottom_edges site.second.upper).mp h with h | h
    · exact site.first_lower_ne_second_upper h.symm
    · exact site.second_lower_ne_second_upper h.symm

private theorem target_port_source_edge
    (pair : ReplacementPair raw) {targetPort : raw.target.Port}
    (hport : targetPort ∈
      raw.target.portsOfEdge (raw.edgeMap pair.lower)) :
    source.portEdge (raw.portEquiv.symm targetPort).1 = pair.lower ∨
      source.portEdge (raw.portEquiv.symm targetPort).1 = pair.upper := by
  apply (pair.fiber _).mp
  let retainedPort : RetainedODeletionPort site :=
    raw.portEquiv.symm targetPort
  calc
    raw.edgeMap (source.portEdge retainedPort.1) =
        raw.target.portEdge (raw.portEquiv retainedPort) :=
      (raw.portEdge_map retainedPort).symm
    _ = raw.target.portEdge targetPort := by simp [retainedPort]
    _ = raw.edgeMap pair.lower :=
      (raw.target.mem_portsOfEdge (raw.edgeMap pair.lower) targetPort).mp hport

private theorem target_port_source_side
    (pair : ReplacementPair raw) {targetPort : raw.target.Port}
    {side : Side}
    (hport : targetPort ∈
      raw.target.portsOfEdgeOnSide (raw.edgeMap pair.lower) side) :
    source.portSide (raw.portEquiv.symm targetPort).1 = side := by
  let retainedPort : RetainedODeletionPort site :=
    raw.portEquiv.symm targetPort
  have htarget :=
    (raw.target.mem_portsOfEdgeOnSide (raw.edgeMap pair.lower)
      side targetPort).mp hport
  calc
    source.portSide retainedPort.1 =
        raw.target.portSide (raw.portEquiv retainedPort) :=
      (raw.portSide_map retainedPort).symm
    _ = raw.target.portSide targetPort := by simp [retainedPort]
    _ = side := htarget.2

private theorem replacement_bottom_card_of_upper_bond
    (hpath : source.LinePathWellFormed) (pair : ReplacementPair raw)
    (hupper : source.edgeForm pair.upper = .bond) :
    (raw.target.portsOfEdgeOnSide (raw.edgeMap pair.lower) .bottom).card = 1 := by
  apply Finset.card_eq_one_iff_existsUnique.mpr
  let sourcePort := hpath.bondOrientation.portOnSide
    (⟨pair.upper, hupper⟩ : source.BondEdge) .bottom
  have hsourceEdge : source.portEdge sourcePort = pair.upper :=
    hpath.bondOrientation.portEdge_portOnSide
      (⟨pair.upper, hupper⟩ : source.BondEdge) .bottom
  have hsourceSide : source.portSide sourcePort = .bottom :=
    hpath.bondOrientation.portSide_portOnSide
      (⟨pair.upper, hupper⟩ : source.BondEdge) .bottom
  have hsourceAtom : source.portAtom sourcePort ≠ site.atom := by
    intro hatom
    apply pair.upper_not_bottom
    apply (source.edgeAtAtomOnSide_iff site.atom .bottom pair.upper).mpr
    exact ⟨sourcePort, hatom, hsourceSide, hsourceEdge⟩
  let retainedPort : RetainedODeletionPort site := ⟨sourcePort, hsourceAtom⟩
  let targetPort := raw.portEquiv retainedPort
  refine ⟨targetPort, ?_, ?_⟩
  · apply (raw.target.mem_portsOfEdgeOnSide
      (raw.edgeMap pair.lower) .bottom targetPort).mpr
    exact ⟨(raw.portEdge_map retainedPort).trans
        ((congrArg raw.edgeMap hsourceEdge).trans pair.maps_eq),
      (raw.portSide_map retainedPort).trans hsourceSide⟩
  · intro other hother
    let otherRetained : RetainedODeletionPort site := raw.portEquiv.symm other
    have hotherName : raw.portEquiv otherRetained = other :=
      raw.portEquiv.apply_symm_apply other
    have hotherEdge := target_port_source_edge raw pair (by
      rw [raw.target.mem_portsOfEdge]
      exact ((raw.target.mem_portsOfEdgeOnSide _ _ other).mp hother).1)
    have hotherSide := target_port_source_side raw pair hother
    rcases hotherEdge with hlower | hupperEdge
    · have hincidence : source.EdgeAtAtomOnSide
          (source.portAtom otherRetained.1) .bottom pair.lower :=
        (source.edgeAtAtomOnSide_iff _ .bottom pair.lower).mpr
          ⟨otherRetained.1, rfl, hotherSide, hlower⟩
      exact False.elim (otherRetained.2
        (hpath.eq_atom_of_edgeAtAtomOnSide hincidence pair.serial.1))
    · have hmem : otherRetained.1 ∈
          source.portsOfEdgeOnSide pair.upper .bottom :=
        (source.mem_portsOfEdgeOnSide pair.upper .bottom _).mpr
          ⟨hupperEdge, hotherSide⟩
      have hchosen : sourcePort ∈
          source.portsOfEdgeOnSide pair.upper .bottom :=
        hpath.bondOrientation.portOnSide_mem
          (⟨pair.upper, hupper⟩ : source.BondEdge) .bottom
      have heq : otherRetained.1 = sourcePort :=
        (Finset.card_eq_one_iff_existsUnique.mp
          (hpath.bondOrientation.bottomPort_card pair.upper hupper)).unique
          hmem hchosen
      calc
        other = raw.portEquiv otherRetained := hotherName.symm
        _ = raw.portEquiv retainedPort := by
          apply congrArg raw.portEquiv
          exact Subtype.ext heq
        _ = targetPort := rfl

private theorem replacement_bottom_card_of_upper_free
    (hpath : source.LinePathWellFormed) (pair : ReplacementPair raw)
    (hupper : source.edgeForm pair.upper = .nonemptyEnd .free) :
    (raw.target.portsOfEdgeOnSide (raw.edgeMap pair.lower) .bottom).card = 0 := by
  apply Finset.card_eq_zero.mpr
  ext other
  constructor
  · intro hother
    exfalso
    let otherRetained : RetainedODeletionPort site := raw.portEquiv.symm other
    have hotherEdge := target_port_source_edge raw pair (by
      rw [raw.target.mem_portsOfEdge]
      exact ((raw.target.mem_portsOfEdgeOnSide _ _ other).mp hother).1)
    have hotherSide := target_port_source_side raw pair hother
    rcases hotherEdge with hlower | hupperEdge
    · have hincidence : source.EdgeAtAtomOnSide
          (source.portAtom otherRetained.1) .bottom pair.lower :=
        (source.edgeAtAtomOnSide_iff _ .bottom pair.lower).mpr
          ⟨otherRetained.1, rfl, hotherSide, hlower⟩
      exact otherRetained.2
        (hpath.eq_atom_of_edgeAtAtomOnSide hincidence pair.serial.1)
    · rcases (source.edgeAtAtomOnSide_iff site.atom .top pair.upper).mp
          pair.serial.2.1 with ⟨sitePort, hsiteAtom, _, hsiteEdge⟩
      have hotherMem : otherRetained.1 ∈ source.portsOfEdge pair.upper :=
        (source.mem_portsOfEdge pair.upper otherRetained.1).mpr hupperEdge
      have hsiteMem : sitePort ∈ source.portsOfEdge pair.upper :=
        (source.mem_portsOfEdge pair.upper sitePort).mpr hsiteEdge
      have heq : otherRetained.1 = sitePort :=
        (Finset.card_eq_one_iff_existsUnique.mp
          (hpath.nonemptyEndArity pair.upper .free hupper)).unique
          hotherMem hsiteMem
      exact otherRetained.2 (by rw [heq, hsiteAtom])
  · simp

private theorem replacement_top_card_of_lower_bond
    (hpath : source.LinePathWellFormed) (pair : ReplacementPair raw)
    (hlower : source.edgeForm pair.lower = .bond) :
    (raw.target.portsOfEdgeOnSide (raw.edgeMap pair.lower) .top).card = 1 := by
  apply Finset.card_eq_one_iff_existsUnique.mpr
  let sourcePort := hpath.bondOrientation.portOnSide
    (⟨pair.lower, hlower⟩ : source.BondEdge) .top
  have hsourceEdge : source.portEdge sourcePort = pair.lower :=
    hpath.bondOrientation.portEdge_portOnSide
      (⟨pair.lower, hlower⟩ : source.BondEdge) .top
  have hsourceSide : source.portSide sourcePort = .top :=
    hpath.bondOrientation.portSide_portOnSide
      (⟨pair.lower, hlower⟩ : source.BondEdge) .top
  have hsourceAtom : source.portAtom sourcePort ≠ site.atom := by
    intro hatom
    apply pair.lower_not_top
    apply (source.edgeAtAtomOnSide_iff site.atom .top pair.lower).mpr
    exact ⟨sourcePort, hatom, hsourceSide, hsourceEdge⟩
  let retainedPort : RetainedODeletionPort site := ⟨sourcePort, hsourceAtom⟩
  let targetPort := raw.portEquiv retainedPort
  refine ⟨targetPort, ?_, ?_⟩
  · apply (raw.target.mem_portsOfEdgeOnSide
      (raw.edgeMap pair.lower) .top targetPort).mpr
    exact ⟨(raw.portEdge_map retainedPort).trans
        (congrArg raw.edgeMap hsourceEdge),
      (raw.portSide_map retainedPort).trans hsourceSide⟩
  · intro other hother
    let otherRetained : RetainedODeletionPort site := raw.portEquiv.symm other
    have hotherName : raw.portEquiv otherRetained = other :=
      raw.portEquiv.apply_symm_apply other
    have hotherEdge := target_port_source_edge raw pair (by
      rw [raw.target.mem_portsOfEdge]
      exact ((raw.target.mem_portsOfEdgeOnSide _ _ other).mp hother).1)
    have hotherSide := target_port_source_side raw pair hother
    rcases hotherEdge with hlowerEdge | hupper
    · have hmem : otherRetained.1 ∈
          source.portsOfEdgeOnSide pair.lower .top :=
        (source.mem_portsOfEdgeOnSide pair.lower .top _).mpr
          ⟨hlowerEdge, hotherSide⟩
      have hchosen : sourcePort ∈
          source.portsOfEdgeOnSide pair.lower .top :=
        hpath.bondOrientation.portOnSide_mem
          (⟨pair.lower, hlower⟩ : source.BondEdge) .top
      have heq : otherRetained.1 = sourcePort :=
        (Finset.card_eq_one_iff_existsUnique.mp
          (hpath.bondOrientation.topPort_card pair.lower hlower)).unique
          hmem hchosen
      calc
        other = raw.portEquiv otherRetained := hotherName.symm
        _ = raw.portEquiv retainedPort := by
          apply congrArg raw.portEquiv
          exact Subtype.ext heq
        _ = targetPort := rfl
    · have hincidence : source.EdgeAtAtomOnSide
          (source.portAtom otherRetained.1) .top pair.upper :=
        (source.edgeAtAtomOnSide_iff _ .top pair.upper).mpr
          ⟨otherRetained.1, rfl, hotherSide, hupper⟩
      exact False.elim (otherRetained.2
        (hpath.eq_atom_of_edgeAtAtomOnSide hincidence pair.serial.2.1))

private theorem replacement_top_card_of_lower_free
    (hpath : source.LinePathWellFormed) (pair : ReplacementPair raw)
    (hlower : source.edgeForm pair.lower = .nonemptyEnd .free) :
    (raw.target.portsOfEdgeOnSide (raw.edgeMap pair.lower) .top).card = 0 := by
  apply Finset.card_eq_zero.mpr
  ext other
  constructor
  · intro hother
    exfalso
    let otherRetained : RetainedODeletionPort site := raw.portEquiv.symm other
    have hotherEdge := target_port_source_edge raw pair (by
      rw [raw.target.mem_portsOfEdge]
      exact ((raw.target.mem_portsOfEdgeOnSide _ _ other).mp hother).1)
    have hotherSide := target_port_source_side raw pair hother
    rcases hotherEdge with hlowerEdge | hupper
    · rcases (source.edgeAtAtomOnSide_iff site.atom .bottom pair.lower).mp
          pair.serial.1 with ⟨sitePort, hsiteAtom, _, hsiteEdge⟩
      have hotherMem : otherRetained.1 ∈ source.portsOfEdge pair.lower :=
        (source.mem_portsOfEdge pair.lower otherRetained.1).mpr hlowerEdge
      have hsiteMem : sitePort ∈ source.portsOfEdge pair.lower :=
        (source.mem_portsOfEdge pair.lower sitePort).mpr hsiteEdge
      have heq : otherRetained.1 = sitePort :=
        (Finset.card_eq_one_iff_existsUnique.mp
          (hpath.nonemptyEndArity pair.lower .free hlower)).unique
          hotherMem hsiteMem
      exact otherRetained.2 (by rw [heq, hsiteAtom])
    · have hincidence : source.EdgeAtAtomOnSide
          (source.portAtom otherRetained.1) .top pair.upper :=
        (source.edgeAtAtomOnSide_iff _ .top pair.upper).mpr
          ⟨otherRetained.1, rfl, hotherSide, hupper⟩
      exact otherRetained.2
        (hpath.eq_atom_of_edgeAtAtomOnSide hincidence pair.serial.2.1)
  · simp

private theorem replacement_ports_card_eq_side_sum
    (pair : ReplacementPair raw) :
    (raw.target.portsOfEdge (raw.edgeMap pair.lower)).card =
      (raw.target.portsOfEdgeOnSide
          (raw.edgeMap pair.lower) .bottom).card +
        (raw.target.portsOfEdgeOnSide
          (raw.edgeMap pair.lower) .top).card := by
  rw [← raw.target.portsOfEdgeOnSide_union (raw.edgeMap pair.lower)]
  exact Finset.card_union_of_disjoint
    (raw.target.disjoint_portsOfEdgeOnSide_bottom_top
      (raw.edgeMap pair.lower))

private theorem replacement_nonemptyEnd_card
    (hpath : source.LinePathWellFormed) (pair : ReplacementPair raw)
    (status : EndStatus)
    (hform : raw.target.edgeForm (raw.edgeMap pair.lower) =
      .nonemptyEnd status) :
    (raw.target.portsOfEdge (raw.edgeMap pair.lower)).card = 1 := by
  rcases pair.splice.exact_cases with
    bondBond | bondFree | freeBond | freeFree
  · simp [bondBond.2.2] at hform
  · rw [replacement_ports_card_eq_side_sum raw pair,
      replacement_bottom_card_of_upper_free raw hpath pair bondFree.2.1,
      replacement_top_card_of_lower_bond raw hpath pair bondFree.1]
  · rw [replacement_ports_card_eq_side_sum raw pair,
      replacement_bottom_card_of_upper_bond raw hpath pair freeBond.2.1,
      replacement_top_card_of_lower_free raw hpath pair freeBond.1]
  · simp [freeFree.2.2] at hform

private theorem replacement_emptyEnd_card
    (hpath : source.LinePathWellFormed) (pair : ReplacementPair raw)
    (hform : raw.target.edgeForm (raw.edgeMap pair.lower) = .emptyEnd) :
    (raw.target.portsOfEdge (raw.edgeMap pair.lower)).card = 0 := by
  have hfree := pair.splice.result_eq_emptyEnd_iff.mp hform
  rw [replacement_ports_card_eq_side_sum raw pair,
    replacement_bottom_card_of_upper_free raw hpath pair hfree.2,
    replacement_top_card_of_lower_free raw hpath pair hfree.1]

/-! ## The three target edge-local clauses -/

private theorem oldTargetEdge_name
    (edge : raw.target.Edge)
    (hfirst : edge ≠ raw.firstReplacement)
    (hsecond : edge ≠ raw.secondReplacement) :
    let old : OldTargetEdge raw.target raw.firstReplacement
        raw.secondReplacement := ⟨edge, hfirst, hsecond⟩
    raw.edgeMap (raw.survivingEdgeEquiv.symm old).1 = edge := by
  intro old
  calc
    raw.edgeMap (raw.survivingEdgeEquiv.symm old).1 =
        (raw.survivingEdgeEquiv (raw.survivingEdgeEquiv.symm old)).1 :=
      (raw.survivingEdgeEquiv_coe _).symm
    _ = edge := congrArg Subtype.val
      (raw.survivingEdgeEquiv.apply_symm_apply old)

theorem bondOrientation
    (hpath : source.LinePathWellFormed) :
    raw.target.BondOrientationWellFormed where
  bottomPort_card := by
    intro edge hedge
    by_cases hfirst : edge = raw.firstReplacement
    · subst edge
      rw [← raw.edgeMap_first_lower] at hedge ⊢
      have hbonds := (firstPair raw).splice.result_eq_bond_iff.mp hedge
      exact replacement_bottom_card_of_upper_bond raw hpath
        (firstPair raw) hbonds.2
    · by_cases hsecond : edge = raw.secondReplacement
      · subst edge
        rw [← raw.edgeMap_second_lower] at hedge ⊢
        have hbonds := (secondPair raw).splice.result_eq_bond_iff.mp hedge
        exact replacement_bottom_card_of_upper_bond raw hpath
          (secondPair raw) hbonds.2
      · let old : OldTargetEdge raw.target raw.firstReplacement
            raw.secondReplacement := ⟨edge, hfirst, hsecond⟩
        let sourceEdge : RetainedODeletionEdge site :=
          raw.survivingEdgeEquiv.symm old
        have hname : raw.edgeMap sourceEdge.1 = edge :=
          oldTargetEdge_name raw edge hfirst hsecond
        have hsource : source.edgeForm sourceEdge.1 = .bond := by
          calc
            source.edgeForm sourceEdge.1 =
                raw.target.edgeForm (raw.edgeMap sourceEdge.1) :=
              (raw.survivingEdgeForm_map sourceEdge).symm
            _ = raw.target.edgeForm edge := by rw [hname]
            _ = .bond := hedge
        calc
          (raw.target.portsOfEdgeOnSide edge .bottom).card =
              (raw.target.portsOfEdgeOnSide
                (raw.edgeMap sourceEdge.1) .bottom).card := by rw [hname]
          _ = (source.portsOfEdgeOnSide sourceEdge.1 .bottom).card :=
            card_portsOfRetainedEdgeOnSide raw sourceEdge .bottom
          _ = 1 := hpath.bondOrientation.bottomPort_card _ hsource
  topPort_card := by
    intro edge hedge
    by_cases hfirst : edge = raw.firstReplacement
    · subst edge
      rw [← raw.edgeMap_first_lower] at hedge ⊢
      have hbonds := (firstPair raw).splice.result_eq_bond_iff.mp hedge
      exact replacement_top_card_of_lower_bond raw hpath
        (firstPair raw) hbonds.1
    · by_cases hsecond : edge = raw.secondReplacement
      · subst edge
        rw [← raw.edgeMap_second_lower] at hedge ⊢
        have hbonds := (secondPair raw).splice.result_eq_bond_iff.mp hedge
        exact replacement_top_card_of_lower_bond raw hpath
          (secondPair raw) hbonds.1
      · let old : OldTargetEdge raw.target raw.firstReplacement
            raw.secondReplacement := ⟨edge, hfirst, hsecond⟩
        let sourceEdge : RetainedODeletionEdge site :=
          raw.survivingEdgeEquiv.symm old
        have hname : raw.edgeMap sourceEdge.1 = edge :=
          oldTargetEdge_name raw edge hfirst hsecond
        have hsource : source.edgeForm sourceEdge.1 = .bond := by
          calc
            source.edgeForm sourceEdge.1 =
                raw.target.edgeForm (raw.edgeMap sourceEdge.1) :=
              (raw.survivingEdgeForm_map sourceEdge).symm
            _ = raw.target.edgeForm edge := by rw [hname]
            _ = .bond := hedge
        calc
          (raw.target.portsOfEdgeOnSide edge .top).card =
              (raw.target.portsOfEdgeOnSide
                (raw.edgeMap sourceEdge.1) .top).card := by rw [hname]
          _ = (source.portsOfEdgeOnSide sourceEdge.1 .top).card :=
            card_portsOfRetainedEdgeOnSide raw sourceEdge .top
          _ = 1 := hpath.bondOrientation.topPort_card _ hsource

theorem nonemptyEndsHaveOnePort
    (hpath : source.LinePathWellFormed) :
    raw.target.NonemptyEndsHaveOnePort := by
  intro edge status hedge
  by_cases hfirst : edge = raw.firstReplacement
  · subst edge
    rw [← raw.edgeMap_first_lower] at hedge ⊢
    exact replacement_nonemptyEnd_card raw hpath (firstPair raw) status hedge
  · by_cases hsecond : edge = raw.secondReplacement
    · subst edge
      rw [← raw.edgeMap_second_lower] at hedge ⊢
      exact replacement_nonemptyEnd_card raw hpath (secondPair raw) status hedge
    · let old : OldTargetEdge raw.target raw.firstReplacement
          raw.secondReplacement := ⟨edge, hfirst, hsecond⟩
      let sourceEdge : RetainedODeletionEdge site :=
        raw.survivingEdgeEquiv.symm old
      have hname : raw.edgeMap sourceEdge.1 = edge :=
        oldTargetEdge_name raw edge hfirst hsecond
      have hsource : source.edgeForm sourceEdge.1 = .nonemptyEnd status := by
        calc
          source.edgeForm sourceEdge.1 =
              raw.target.edgeForm (raw.edgeMap sourceEdge.1) :=
            (raw.survivingEdgeForm_map sourceEdge).symm
          _ = raw.target.edgeForm edge := by rw [hname]
          _ = .nonemptyEnd status := hedge
      calc
        (raw.target.portsOfEdge edge).card =
            (raw.target.portsOfEdge (raw.edgeMap sourceEdge.1)).card := by
          rw [hname]
        _ = (source.portsOfEdge sourceEdge.1).card :=
          card_portsOfRetainedEdge raw sourceEdge
        _ = 1 := hpath.nonemptyEndArity _ status hsource

theorem emptyEndsHaveNoPorts
    (hpath : source.LinePathWellFormed) :
    raw.target.EmptyEndsHaveNoPorts := by
  intro edge hedge
  by_cases hfirst : edge = raw.firstReplacement
  · subst edge
    rw [← raw.edgeMap_first_lower] at hedge ⊢
    exact replacement_emptyEnd_card raw hpath (firstPair raw) hedge
  · by_cases hsecond : edge = raw.secondReplacement
    · subst edge
      rw [← raw.edgeMap_second_lower] at hedge ⊢
      exact replacement_emptyEnd_card raw hpath (secondPair raw) hedge
    · let old : OldTargetEdge raw.target raw.firstReplacement
          raw.secondReplacement := ⟨edge, hfirst, hsecond⟩
      let sourceEdge : RetainedODeletionEdge site :=
        raw.survivingEdgeEquiv.symm old
      have hname : raw.edgeMap sourceEdge.1 = edge :=
        oldTargetEdge_name raw edge hfirst hsecond
      have hsource : source.edgeForm sourceEdge.1 = .emptyEnd := by
        calc
          source.edgeForm sourceEdge.1 =
              raw.target.edgeForm (raw.edgeMap sourceEdge.1) :=
            (raw.survivingEdgeForm_map sourceEdge).symm
          _ = raw.target.edgeForm edge := by rw [hname]
          _ = .emptyEnd := hedge
      calc
        (raw.target.portsOfEdge edge).card =
            (raw.target.portsOfEdge (raw.edgeMap sourceEdge.1)).card := by
          rw [hname]
        _ = (source.portsOfEdge sourceEdge.1).card :=
          card_portsOfRetainedEdge raw sourceEdge
        _ = 0 := hpath.emptyEndArity _ hsource

end ODeletionRawIncidenceAtSiteResult

end

end Boltzmann.Molecule
