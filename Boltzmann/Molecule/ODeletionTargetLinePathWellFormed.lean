module

public import Boltzmann.Molecule.ODeletionEndTransport
public import Boltzmann.Molecule.ODeletionReplacementArity

/-!
# Line paths for raw O-deletion targets

This module proves that exact raw O-deletion preserves the full oriented
particle-line path certificate.  A source line is transported in one of three
ways: a line disjoint from the deleted atom maps constructor by constructor,
a line through either deleted strand contracts its unique site transition,
and the two-edge free/free case becomes the one-edge empty line.

The contraction records literal edge and atom lists.  This makes edge and atom
nodup, exact target edge fibers, and chosen endpoint compatibility explicit;
no target well-formedness assumption is used.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletionRawIncidenceAtSiteResult

variable {source : RawIncidence} {site : ODeletionSite source}
  (raw : ODeletionRawIncidenceAtSiteResult source site)

/-! ## Exact particle-line edge fibers -/

/-- A target edge belongs to the transported line exactly when it is the
quotient image of a source edge on that line. -/
private theorem mem_edgesOfLine_lineEquiv_iff
    (line : source.Line) (targetEdge : raw.target.Edge) :
    targetEdge ∈ raw.target.edgesOfLine (raw.lineEquiv line) ↔
      ∃ sourceEdge ∈ source.edgesOfLine line,
        raw.edgeMap sourceEdge = targetEdge := by
  constructor
  · intro htarget
    obtain ⟨sourceEdge, hedge⟩ := raw.edgeMap_surjective targetEdge
    refine ⟨sourceEdge, ?_, hedge⟩
    apply (source.mem_edgesOfLine line sourceEdge).mpr
    apply raw.lineEquiv.injective
    calc
      raw.lineEquiv (source.lineOfEdge sourceEdge) =
          raw.target.lineOfEdge (raw.edgeMap sourceEdge) :=
        (raw.lineOfEdge_map sourceEdge).symm
      _ = raw.target.lineOfEdge targetEdge := by rw [hedge]
      _ = raw.lineEquiv line :=
        (raw.target.mem_edgesOfLine (raw.lineEquiv line) targetEdge).mp htarget
  · rintro ⟨sourceEdge, hsource, rfl⟩
    apply (raw.target.mem_edgesOfLine (raw.lineEquiv line) _).mpr
    rw [raw.lineOfEdge_map]
    exact congrArg raw.lineEquiv
      ((source.mem_edgesOfLine line sourceEdge).mp hsource)

/-- The complete target edge fiber is the finite image of the complete source
fiber under the two-pair quotient map. -/
private theorem edgesOfLine_lineEquiv_eq_image (line : source.Line) :
    raw.target.edgesOfLine (raw.lineEquiv line) =
      (source.edgesOfLine line).image raw.edgeMap := by
  ext targetEdge
  rw [raw.mem_edgesOfLine_lineEquiv_iff]
  simp only [Finset.mem_image]

/-- Mapping the exact source traversal gives the exact target edge fiber as a
finset.  The mapped list can contain one adjacent duplicate at the deleted
site; this theorem deliberately records only its exact carrier. -/
private theorem map_traversal_edges_toFinset
    (line : source.Line) {incoming top : source.Edge} {atom : source.Atom}
    (walk : source.LineTraversal incoming atom top)
    (hexact : walk.edges.toFinset = source.edgesOfLine line) :
    (walk.edges.map raw.edgeMap).toFinset =
      raw.target.edgesOfLine (raw.lineEquiv line) := by
  rw [raw.edgesOfLine_lineEquiv_eq_image]
  ext targetEdge
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨sourceEdge, hsource, rfl⟩
    have hmem : sourceEdge ∈ walk.edges.toFinset := by simpa using hsource
    rw [hexact] at hmem
    exact ⟨sourceEdge, hmem, rfl⟩
  · rintro ⟨sourceEdge, hsource, rfl⟩
    have hmem : sourceEdge ∈ walk.edges.toFinset := by
      rw [hexact]
      exact hsource
    exact ⟨sourceEdge, by simpa using hmem, rfl⟩

/-- Removing repetitions from the quotient edge list leaves a nodup ordered
list with the exact target edge carrier. -/
private theorem dedup_map_traversal_edges
    (line : source.Line) {incoming top : source.Edge} {atom : source.Atom}
    (walk : source.LineTraversal incoming atom top)
    (hexact : walk.edges.toFinset = source.edgesOfLine line) :
    (walk.edges.map raw.edgeMap).dedup.Nodup ∧
      (walk.edges.map raw.edgeMap).dedup.toFinset =
        raw.target.edgesOfLine (raw.lineEquiv line) := by
  constructor
  · exact List.nodup_dedup _
  · apply Finset.ext
    intro targetEdge
    simpa only [List.mem_toFinset, List.mem_dedup] using
      Finset.ext_iff.mp (raw.map_traversal_edges_toFinset line walk hexact)
        targetEdge

/-! ## Local traversal transport -/

/-- Incidence at a retained atom is carried through the edge quotient. -/
private theorem edgeAtAtomOnSide_map
    (atom : source.Atom) (hatom : atom ≠ site.atom)
    {side : Side} {edge : source.Edge}
    (hincidence : source.EdgeAtAtomOnSide atom side edge) :
    raw.target.EdgeAtAtomOnSide
      (raw.atomEquiv ⟨atom, hatom⟩) side (raw.edgeMap edge) := by
  rw [source.edgeAtAtomOnSide_iff] at hincidence
  rcases hincidence with ⟨port, hPortAtom, hPortSide, hPortEdge⟩
  have hRetained : source.portAtom port ≠ site.atom := by
    intro heq
    exact hatom (hPortAtom.symm.trans heq)
  let retainedPort : RetainedODeletionPort site := ⟨port, hRetained⟩
  rw [raw.target.edgeAtAtomOnSide_iff]
  refine ⟨raw.portEquiv retainedPort, ?_, ?_, ?_⟩
  · rw [raw.portAtom_map]
    apply congrArg raw.atomEquiv
    exact Subtype.ext hPortAtom
  · exact (raw.portSide_map retainedPort).trans hPortSide
  · exact (raw.portEdge_map retainedPort).trans
      (congrArg raw.edgeMap hPortEdge)

/-- A serial transition at a retained atom maps to a target serial
transition. -/
private theorem serialAt_map
    (atom : source.Atom) (hatom : atom ≠ site.atom)
    {lower upper : source.Edge} (hserial : source.SerialAt atom lower upper) :
    raw.target.SerialAt (raw.atomEquiv ⟨atom, hatom⟩)
      (raw.edgeMap lower) (raw.edgeMap upper) := by
  refine ⟨raw.edgeAtAtomOnSide_map atom hatom hserial.1,
    raw.edgeAtAtomOnSide_map atom hatom hserial.2.1, ?_⟩
  rw [raw.lineOfEdge_map, raw.lineOfEdge_map, hserial.2.2]

/-- A bond whose two endpoint atoms survive cannot be one of the four edges
at the deleted atom. -/
private theorem not_mem_removedEdges_of_parentVia_retained
    (hpath : source.LinePathWellFormed)
    {edge : source.Edge} {parent child : source.Atom}
    (hparent : parent ≠ site.atom) (hchild : child ≠ site.atom)
    (hvia : source.ParentVia edge parent child) :
    edge ∉ site.removedEdges := by
  intro hremoved
  rcases (site.mem_removedEdges_iff edge).mp hremoved with
    rfl | rfl | rfl | rfl
  · exact hparent
      (hpath.eq_atom_of_edgeAtAtomOnSide hvia.2.1 site.first.serial.1)
  · exact hchild
      (hpath.eq_atom_of_edgeAtAtomOnSide hvia.2.2
        site.first.serial.2.1)
  · exact hparent
      (hpath.eq_atom_of_edgeAtAtomOnSide hvia.2.1 site.second.serial.1)
  · exact hchild
      (hpath.eq_atom_of_edgeAtAtomOnSide hvia.2.2
        site.second.serial.2.1)

/-- A parent step whose two atoms survive maps without modification. -/
private theorem parentVia_map
    (hpath : source.LinePathWellFormed)
    {edge : source.Edge} {parent child : source.Atom}
    (hparent : parent ≠ site.atom) (hchild : child ≠ site.atom)
    (hvia : source.ParentVia edge parent child) :
    raw.target.ParentVia (raw.edgeMap edge)
      (raw.atomEquiv ⟨parent, hparent⟩)
      (raw.atomEquiv ⟨child, hchild⟩) := by
  have hretained : edge ∉ site.removedEdges :=
    not_mem_removedEdges_of_parentVia_retained hpath hparent hchild hvia
  refine ⟨?_, raw.edgeAtAtomOnSide_map parent hparent hvia.2.1,
    raw.edgeAtAtomOnSide_map child hchild hvia.2.2⟩
  exact (raw.survivingEdgeForm_map ⟨edge, hretained⟩).trans hvia.1

/-- The two source bonds on the first strand fuse to the correctly oriented
target replacement bond. -/
private theorem first_parentVia_splice_map
    {parent child : source.Atom}
    (hparent : parent ≠ site.atom) (hchild : child ≠ site.atom)
    (hlower : source.ParentVia site.first.lower site.atom child)
    (hupper : source.ParentVia site.first.upper parent site.atom) :
    raw.target.ParentVia raw.firstReplacement
      (raw.atomEquiv ⟨parent, hparent⟩)
      (raw.atomEquiv ⟨child, hchild⟩) := by
  have hform : raw.target.edgeForm raw.firstReplacement = .bond :=
    (raw.firstReplacementForm.result_eq_bond_iff).2 ⟨hlower.1, hupper.1⟩
  refine ⟨hform, ?_, ?_⟩
  · simpa only [raw.edgeMap_first_upper] using
      raw.edgeAtAtomOnSide_map parent hparent hupper.2.1
  · simpa only [raw.edgeMap_first_lower] using
      raw.edgeAtAtomOnSide_map child hchild hlower.2.2

/-- The two source bonds on the second strand fuse to the correctly oriented
target replacement bond. -/
private theorem second_parentVia_splice_map
    {parent child : source.Atom}
    (hparent : parent ≠ site.atom) (hchild : child ≠ site.atom)
    (hlower : source.ParentVia site.second.lower site.atom child)
    (hupper : source.ParentVia site.second.upper parent site.atom) :
    raw.target.ParentVia raw.secondReplacement
      (raw.atomEquiv ⟨parent, hparent⟩)
      (raw.atomEquiv ⟨child, hchild⟩) := by
  have hform : raw.target.edgeForm raw.secondReplacement = .bond :=
    (raw.secondReplacementForm.result_eq_bond_iff).2 ⟨hlower.1, hupper.1⟩
  refine ⟨hform, ?_, ?_⟩
  · simpa only [raw.edgeMap_second_upper] using
      raw.edgeAtAtomOnSide_map parent hparent hupper.2.1
  · simpa only [raw.edgeMap_second_lower] using
      raw.edgeAtAtomOnSide_map child hchild hlower.2.2

/-- Generic form of the two-bond fusion used by traversal contraction. -/
private theorem parentVia_splice_map
    {lower upper : source.Edge}
    (maps_eq : raw.edgeMap upper = raw.edgeMap lower)
    (splice : OSpliceEdgeForms
      (source.edgeForm lower) (source.edgeForm upper)
      (raw.target.edgeForm (raw.edgeMap lower)))
    {parent child : source.Atom}
    (hparent : parent ≠ site.atom) (hchild : child ≠ site.atom)
    (hlower : source.ParentVia lower site.atom child)
    (hupper : source.ParentVia upper parent site.atom) :
    raw.target.ParentVia (raw.edgeMap lower)
      (raw.atomEquiv ⟨parent, hparent⟩)
      (raw.atomEquiv ⟨child, hchild⟩) := by
  have hform : raw.target.edgeForm (raw.edgeMap lower) = .bond :=
    (splice.result_eq_bond_iff).2 ⟨hlower.1, hupper.1⟩
  refine ⟨hform, ?_, ?_⟩
  · rw [← maps_eq]
    exact raw.edgeAtAtomOnSide_map parent hparent hupper.2.1
  · exact raw.edgeAtAtomOnSide_map child hchild hlower.2.2

private def retainedAtomOption (atom : source.Atom) : Option raw.target.Atom :=
  if hatom : atom ≠ site.atom then some (raw.atomEquiv ⟨atom, hatom⟩)
  else none

/-- A traversal avoiding the deleted atom maps constructor-for-constructor to
the quotient target, with literal edge and filtered-atom lists. -/
private theorem exists_mapLineTraversal_of_site_not_mem
    (hpath : source.LinePathWellFormed)
    {incoming top : source.Edge} {atom : source.Atom}
    (walk : source.LineTraversal incoming atom top)
    (hatom : atom ≠ site.atom)
    (haway : site.atom ∉ walk.atoms) :
    ∃ targetWalk : raw.target.LineTraversal (raw.edgeMap incoming)
        (raw.atomEquiv ⟨atom, hatom⟩)
        (raw.edgeMap top),
      targetWalk.edges = walk.edges.map raw.edgeMap ∧
        targetWalk.atoms = walk.atoms.filterMap (raw.retainedAtomOption) := by
  induction walk with
  | @finish incoming top atom serial =>
      let targetWalk :=
        RawIncidence.LineTraversal.finish (raw.serialAt_map atom hatom serial)
      refine ⟨targetWalk, ?_, ?_⟩
      · rfl
      · simp [targetWalk, retainedAtomOption, hatom]
  | @step incoming bond top child parent serial parentVia rest ih =>
      have hchild : child ≠ site.atom := hatom
      have hrestAway : site.atom ∉ rest.atoms := by
        intro hmem
        exact haway (by simp [hmem])
      have hparent : parent ≠ site.atom := by
        intro heq
        apply hrestAway
        simpa [heq] using rest.current_mem_atoms
      obtain ⟨targetRest, hrestEdges, hrestAtoms⟩ := ih hparent hrestAway
      have hserial := raw.serialAt_map child hchild serial
      have hparentVia := raw.parentVia_map hpath hparent hchild parentVia
      let targetWalk :=
        RawIncidence.LineTraversal.step hserial hparentVia targetRest
      refine ⟨targetWalk, ?_, ?_⟩
      · simp [targetWalk, hrestEdges]
      · simp [targetWalk, hrestAtoms, retainedAtomOption, hchild]

private theorem lower_mem_edges_of_mem_transitions
    {incoming top lower upper : source.Edge} {start atom : source.Atom}
    (walk : source.LineTraversal incoming start top)
    (hmem : (lower, atom, upper) ∈ walk.transitions) :
    lower ∈ walk.edges := by
  induction walk with
  | finish =>
      simp only [RawIncidence.LineTraversal.transitions,
        List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      simp
  | step serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.transitions,
        List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · rcases hhead with ⟨rfl, rfl, rfl⟩
        simp
      · simp [ih htail]

private theorem upper_mem_edges_of_mem_transitions
    {incoming top lower upper : source.Edge} {start atom : source.Atom}
    (walk : source.LineTraversal incoming start top)
    (hmem : (lower, atom, upper) ∈ walk.transitions) :
    upper ∈ walk.edges := by
  induction walk with
  | finish =>
      simp only [RawIncidence.LineTraversal.transitions,
        List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      simp
  | step serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.transitions,
        List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · rcases hhead with ⟨rfl, rfl, rfl⟩
        simp
      · simp [ih htail]

/-- Every atom recorded by a traversal is the atom of one of its recorded
transitions. -/
private theorem exists_transition_of_mem_atoms
    {incoming top : source.Edge} {start atom : source.Atom}
    (walk : source.LineTraversal incoming start top)
    (hmem : atom ∈ walk.atoms) :
    ∃ lower upper, (lower, atom, upper) ∈ walk.transitions := by
  induction walk with
  | @finish incoming top start serial =>
      simp only [RawIncidence.LineTraversal.atoms, List.mem_singleton] at hmem
      subst atom
      exact ⟨incoming, top, by simp⟩
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.atoms, List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact ⟨incoming, bond, by simp⟩
      · obtain ⟨lower, upper, htransition⟩ := ih htail
        exact ⟨lower, upper, by simp [htransition]⟩

/-- Contract one specified traversal transition through the deleted atom.
The second conjunct gives the exact target start atom whenever the source
start survives; the first conjunct covers the sole edge-only case. -/
private theorem contractLineTraversalAtTransition_exists
    (hpath : source.LinePathWellFormed)
    {lower upper incoming top : source.Edge} {atom : source.Atom}
    (maps_eq : raw.edgeMap upper = raw.edgeMap lower)
    (splice : OSpliceEdgeForms
      (source.edgeForm lower) (source.edgeForm upper)
      (raw.target.edgeForm (raw.edgeMap lower)))
    (walk : source.LineTraversal incoming atom top)
    (hnodupEdges : walk.edges.Nodup)
    (hnodup : walk.atoms.Nodup)
    (htransition : (lower, site.atom, upper) ∈ walk.transitions) :
    ((raw.edgeMap incoming = raw.edgeMap top ∧ atom = site.atom ∧
        (walk.edges.erase lower).map raw.edgeMap = [raw.edgeMap top] ∧
        walk.atoms.filterMap (raw.retainedAtomOption) = []) ∨
      ∃ start : RetainedODeletionAtom site,
        ∃ targetWalk : raw.target.LineTraversal (raw.edgeMap incoming)
            (raw.atomEquiv start) (raw.edgeMap top),
          targetWalk.edges = (walk.edges.erase lower).map raw.edgeMap ∧
            targetWalk.atoms =
              walk.atoms.filterMap (raw.retainedAtomOption)) ∧
      (∀ hatom : atom ≠ site.atom,
        ∃ targetWalk : raw.target.LineTraversal (raw.edgeMap incoming)
            (raw.atomEquiv ⟨atom, hatom⟩) (raw.edgeMap top),
          targetWalk.edges = (walk.edges.erase lower).map raw.edgeMap ∧
            targetWalk.atoms =
              walk.atoms.filterMap (raw.retainedAtomOption)) := by
  induction walk with
  | @finish incoming top atom serial =>
      simp only [RawIncidence.LineTraversal.transitions,
        List.mem_singleton, Prod.mk.injEq] at htransition
      rcases htransition with ⟨rfl, rfl, rfl⟩
      constructor
      · refine Or.inl ⟨maps_eq.symm, rfl, ?_, ?_⟩
        · simp
        · simp [retainedAtomOption]
      · intro hatom
        exact False.elim (hatom rfl)
  | @step incoming bond top child parent serial parentVia rest ih =>
      have hedgeparts : incoming ∉ rest.edges ∧ rest.edges.Nodup := by
        simpa only [RawIncidence.LineTraversal.edges, List.nodup_cons] using
          hnodupEdges
      have hparts : child ∉ rest.atoms ∧ rest.atoms.Nodup := by
        simpa only [RawIncidence.LineTraversal.atoms, List.nodup_cons] using
          hnodup
      simp only [RawIncidence.LineTraversal.transitions,
        List.mem_cons] at htransition
      rcases htransition with hhead | htail
      · rcases hhead with ⟨rfl, rfl, rfl⟩
        have hrestAway : site.atom ∉ rest.atoms := hparts.1
        have hparent : parent ≠ site.atom := by
          intro heq
          exact hrestAway (by simpa [heq] using rest.current_mem_atoms)
        obtain ⟨targetRest, hrestEdges, hrestAtoms⟩ :=
          raw.exists_mapLineTraversal_of_site_not_mem hpath rest hparent
            hrestAway
        have packed :
            ∃ targetRest' : raw.target.LineTraversal (raw.edgeMap upper)
                (raw.atomEquiv ⟨parent, hparent⟩) (raw.edgeMap top),
              targetRest'.edges = rest.edges.map raw.edgeMap ∧
                targetRest'.atoms =
                  rest.atoms.filterMap (raw.retainedAtomOption) :=
          ⟨targetRest, hrestEdges, hrestAtoms⟩
        rw [maps_eq] at packed
        obtain ⟨targetRest, hrestEdges, hrestAtoms⟩ := packed
        constructor
        · refine Or.inr ⟨⟨parent, hparent⟩, targetRest, ?_, ?_⟩
          · simpa using hrestEdges
          · simpa [retainedAtomOption] using hrestAtoms
        · intro hatom
          exact False.elim (hatom rfl)
      · have hsiteMem : site.atom ∈ rest.atoms :=
          rest.atom_mem_atoms_of_mem_transitions htail
        have hlowerRest : lower ∈ rest.edges :=
          lower_mem_edges_of_mem_transitions rest htail
        have hincomingNeLower : incoming ≠ lower := by
          intro heq
          subst incoming
          exact hedgeparts.1 hlowerRest
        have hchild : child ≠ site.atom := by
          intro heq
          exact hparts.1 (by simpa [heq] using hsiteMem)
        have buildRetained :
            ∃ targetWalk : raw.target.LineTraversal (raw.edgeMap incoming)
                (raw.atomEquiv ⟨child, hchild⟩) (raw.edgeMap top),
              targetWalk.edges =
                  ((RawIncidence.LineTraversal.step serial parentVia rest).edges
                    |>.erase lower).map raw.edgeMap ∧
                targetWalk.atoms =
                  ((RawIncidence.LineTraversal.step serial parentVia rest).atoms
                    |>.filterMap (raw.retainedAtomOption)) := by
          by_cases hparent : parent = site.atom
          · subst parent
            cases rest with
            | @finish bond top parent siteSerial =>
                simp only [RawIncidence.LineTraversal.transitions,
                  List.mem_singleton, Prod.mk.injEq] at htail
                rcases htail with ⟨hlower, _, hupper⟩
                subst bond
                subst top
                have hserialTarget := raw.serialAt_map child hchild serial
                let targetWalk : raw.target.LineTraversal
                    (raw.edgeMap incoming) (raw.atomEquiv ⟨child, hchild⟩)
                    (raw.edgeMap upper) := by
                  apply RawIncidence.LineTraversal.finish
                  simpa only [maps_eq] using hserialTarget
                refine ⟨targetWalk, ?_, ?_⟩
                · simp [targetWalk, hincomingNeLower]
                · simp [targetWalk, retainedAtomOption, hchild]
            | @step bond nextBond top parent nextParent siteSerial
                nextParentVia rest₂ =>
                have hrestNodup :
                    (RawIncidence.LineTraversal.atoms
                      (RawIncidence.LineTraversal.step siteSerial
                        nextParentVia rest₂)).Nodup := hparts.2
                have hedgeEq :=
                  (RawIncidence.LineTraversal.step siteSerial nextParentVia rest₂)
                    |>.edges_eq_of_mem_transitions_of_same_atom
                      hrestNodup
                      (show (bond, site.atom, nextBond) ∈
                          (RawIncidence.LineTraversal.step siteSerial
                            nextParentVia rest₂).transitions by simp)
                      htail
                have hlower : bond = lower := hedgeEq.1
                have hupper : nextBond = upper := hedgeEq.2
                subst bond
                subst nextBond
                have hrest₂Away : site.atom ∉ rest₂.atoms := by
                  have hsplit :
                      site.atom ∉ rest₂.atoms ∧ rest₂.atoms.Nodup := by
                    simpa only [RawIncidence.LineTraversal.atoms,
                      List.nodup_cons] using hrestNodup
                  exact hsplit.1
                have hnextParent : nextParent ≠ site.atom := by
                  intro heq
                  exact hrest₂Away
                    (by simpa [heq] using rest₂.current_mem_atoms)
                obtain ⟨targetRest, hrestEdges, hrestAtoms⟩ :=
                  raw.exists_mapLineTraversal_of_site_not_mem hpath rest₂
                    hnextParent hrest₂Away
                have packed :
                    ∃ targetRest' : raw.target.LineTraversal
                        (raw.edgeMap upper)
                        (raw.atomEquiv ⟨nextParent, hnextParent⟩)
                        (raw.edgeMap top),
                      targetRest'.edges = rest₂.edges.map raw.edgeMap ∧
                        targetRest'.atoms =
                          rest₂.atoms.filterMap (raw.retainedAtomOption) :=
                  ⟨targetRest, hrestEdges, hrestAtoms⟩
                rw [maps_eq] at packed
                obtain ⟨targetRest, hrestEdges, hrestAtoms⟩ := packed
                have hserialTarget := raw.serialAt_map child hchild serial
                have hparentTarget := raw.parentVia_splice_map maps_eq splice
                  hnextParent hchild parentVia nextParentVia
                let targetWalk := RawIncidence.LineTraversal.step
                  hserialTarget hparentTarget targetRest
                refine ⟨targetWalk, ?_, ?_⟩
                · simp [targetWalk, hincomingNeLower, hrestEdges]
                · simp [targetWalk, retainedAtomOption, hchild, hrestAtoms]
          · obtain ⟨targetRest, hrestEdges, hrestAtoms⟩ :=
              (ih hedgeparts.2 hparts.2 htail).2 hparent
            have hserialTarget := raw.serialAt_map child hchild serial
            have hparentTarget :=
              raw.parentVia_map hpath hparent hchild parentVia
            let targetWalk := RawIncidence.LineTraversal.step
              hserialTarget hparentTarget targetRest
            refine ⟨targetWalk, ?_, ?_⟩
            · simp [targetWalk, hincomingNeLower, hrestEdges]
            · simp [targetWalk, retainedAtomOption, hchild, hrestAtoms]
        obtain ⟨targetWalk, htargetEdges, htargetAtoms⟩ := buildRetained
        constructor
        · exact Or.inr
            ⟨⟨child, hchild⟩, targetWalk, htargetEdges, htargetAtoms⟩
        · intro hatom
          have hproof : (⟨child, hatom⟩ : RetainedODeletionAtom site) =
              ⟨child, hchild⟩ := Subtype.ext rfl
          have resultForHchild :
              ∃ targetWalk' : raw.target.LineTraversal (raw.edgeMap incoming)
                  (raw.atomEquiv ⟨child, hchild⟩) (raw.edgeMap top),
                targetWalk'.edges =
                    ((RawIncidence.LineTraversal.step serial parentVia rest).edges
                      |>.erase lower).map raw.edgeMap ∧
                  targetWalk'.atoms =
                    ((RawIncidence.LineTraversal.step serial parentVia rest).atoms
                      |>.filterMap (raw.retainedAtomOption)) :=
            ⟨targetWalk, htargetEdges, htargetAtoms⟩
          simpa only [hproof] using resultForHchild

/-! ## Exactness of the contracted edge list -/

private theorem transition_eq_site_strand
    {incoming top lower upper : source.Edge} {start : source.Atom}
    (walk : source.LineTraversal incoming start top)
    (htransition : (lower, site.atom, upper) ∈ walk.transitions) :
    (lower = site.first.lower ∧ upper = site.first.upper) ∨
      (lower = site.second.lower ∧ upper = site.second.upper) := by
  have hserial := walk.serialAt_of_mem_transitions htransition
  rcases (site.bottom_edges lower).mp hserial.1 with hlower | hlower <;>
    rcases (site.top_edges upper).mp hserial.2.1 with hupper | hupper
  · exact Or.inl ⟨hlower, hupper⟩
  · exfalso
    apply site.distinct_lines
    calc
      source.lineOfEdge site.first.lower = source.lineOfEdge lower := by
        rw [hlower]
      _ = source.lineOfEdge upper := hserial.2.2
      _ = source.lineOfEdge site.second.upper := by rw [hupper]
      _ = source.lineOfEdge site.second.lower :=
        site.second.lineOfEdge_upper_eq_lower
  · exfalso
    apply site.distinct_lines
    calc
      source.lineOfEdge site.first.lower = source.lineOfEdge site.first.upper :=
        site.first.serial.2.2
      _ = source.lineOfEdge upper := by rw [hupper]
      _ = source.lineOfEdge lower := hserial.2.2.symm
      _ = source.lineOfEdge site.second.lower := by rw [hlower]
  · exact Or.inr ⟨hlower, hupper⟩

/-- A traversal whose particle-line owner is neither strand through the
deleted atom cannot visit that atom. -/
private theorem site_not_mem_atoms_of_line_ne
    {incoming top : source.Edge} {start : source.Atom}
    (walk : source.LineTraversal incoming start top)
    (hfirst : source.lineOfEdge site.first.lower ≠
      source.lineOfEdge incoming)
    (hsecond : source.lineOfEdge site.second.lower ≠
      source.lineOfEdge incoming) :
    site.atom ∉ walk.atoms := by
  intro hmem
  obtain ⟨lower, upper, htransition⟩ :=
    exists_transition_of_mem_atoms walk hmem
  have hlowerMem : lower ∈ walk.edges :=
    lower_mem_edges_of_mem_transitions walk htransition
  have hlowerLine : source.lineOfEdge lower =
      source.lineOfEdge incoming :=
    walk.lineOfEdge_eq_of_mem_edges rfl hlowerMem
  rcases transition_eq_site_strand (site := site) walk htransition with
    hstrand | hstrand
  · exact hfirst (by simpa only [hstrand.1] using hlowerLine)
  · exact hsecond (by simpa only [hstrand.1] using hlowerLine)

/-- Away from the two deleted strands, mapping preserves edge-list nodup. -/
private theorem nodup_map_edges_of_line_ne
    {incoming top : source.Edge} {start : source.Atom}
    (walk : source.LineTraversal incoming start top)
    (hnodup : walk.edges.Nodup)
    (hfirst : source.lineOfEdge site.first.lower ≠
      source.lineOfEdge incoming)
    (hsecond : source.lineOfEdge site.second.lower ≠
      source.lineOfEdge incoming) :
    (walk.edges.map raw.edgeMap).Nodup := by
  apply List.Nodup.map_on
  · intro first hfirstMem second hsecondMem hmaps
    rcases (raw.edgeMap_eq_iff first second).mp hmaps with
      heq | hfirstFiber | hsecondFiber
    · exact heq
    · have firstCases : first = site.first.lower ∨
          first = site.first.upper := by
        simpa [OStrandAt.edges] using hfirstFiber.1
      have hline : source.lineOfEdge first =
          source.lineOfEdge incoming :=
        walk.lineOfEdge_eq_of_mem_edges rfl hfirstMem
      apply False.elim
      apply hfirst
      rcases firstCases with rfl | rfl
      · exact hline
      · exact site.first.serial.2.2.trans hline
    · have firstCases : first = site.second.lower ∨
          first = site.second.upper := by
        simpa [OStrandAt.edges] using hsecondFiber.1
      have hline : source.lineOfEdge first =
          source.lineOfEdge incoming :=
        walk.lineOfEdge_eq_of_mem_edges rfl hfirstMem
      apply False.elim
      apply hsecond
      rcases firstCases with rfl | rfl
      · exact hline
      · exact site.second.serial.2.2.trans hline
  · exact hnodup

private theorem lineOfEdge_eq_of_mem_pair
    {incoming top : source.Edge} {start : source.Atom}
    (walk : source.LineTraversal incoming start top)
    {first second : source.Edge}
    (hfirst : first ∈ walk.edges) (hsecond : second ∈ walk.edges) :
    source.lineOfEdge first = source.lineOfEdge second := by
  exact (walk.lineOfEdge_eq_of_mem_edges rfl hfirst).trans
    (walk.lineOfEdge_eq_of_mem_edges rfl hsecond).symm

private theorem edgeMap_injective_on_erase_transition
    {incoming top lower upper : source.Edge} {start : source.Atom}
    (walk : source.LineTraversal incoming start top)
    (hnodup : walk.edges.Nodup)
    (htransition : (lower, site.atom, upper) ∈ walk.transitions) :
    Set.InjOn raw.edgeMap {edge | edge ∈ walk.edges.erase lower} := by
  intro first hfirst second hsecond hmaps
  have hfirstParts : first ≠ lower ∧ first ∈ walk.edges :=
    hnodup.mem_erase_iff.mp hfirst
  have hsecondParts : second ≠ lower ∧ second ∈ walk.edges :=
    hnodup.mem_erase_iff.mp hsecond
  rcases (raw.edgeMap_eq_iff first second).mp hmaps with
    heq | hfirstFiber | hsecondFiber
  · exact heq
  · have firstCases : first = site.first.lower ∨
        first = site.first.upper := by
      simpa [OStrandAt.edges] using hfirstFiber.1
    have secondCases : second = site.first.lower ∨
        second = site.first.upper := by
      simpa [OStrandAt.edges] using hfirstFiber.2
    rcases transition_eq_site_strand (site := site) walk htransition with
      chosenFirst | chosenSecond
    · rcases firstCases with h | h <;> rcases secondCases with h' | h'
      · exact h.trans h'.symm
      · exact False.elim (hfirstParts.1 (h.trans chosenFirst.1.symm))
      · exact False.elim (hsecondParts.1 (h'.trans chosenFirst.1.symm))
      · exact h.trans h'.symm
    · have hlines := lineOfEdge_eq_of_mem_pair walk
          hfirstParts.2
          (lower_mem_edges_of_mem_transitions walk htransition)
      rcases firstCases with h | h
      · rw [h, chosenSecond.1] at hlines
        exact False.elim (site.distinct_lines hlines)
      · rw [h, chosenSecond.1] at hlines
        exact False.elim
          (site.distinct_lines (site.first.serial.2.2.trans hlines))
  · have firstCases : first = site.second.lower ∨
        first = site.second.upper := by
      simpa [OStrandAt.edges] using hsecondFiber.1
    have secondCases : second = site.second.lower ∨
        second = site.second.upper := by
      simpa [OStrandAt.edges] using hsecondFiber.2
    rcases transition_eq_site_strand (site := site) walk htransition with
      chosenFirst | chosenSecond
    · have hlines := lineOfEdge_eq_of_mem_pair walk
          (lower_mem_edges_of_mem_transitions walk htransition)
          hfirstParts.2
      rcases firstCases with h | h
      · rw [chosenFirst.1, h] at hlines
        exact False.elim (site.distinct_lines hlines)
      · rw [chosenFirst.1, h] at hlines
        exact False.elim
          (site.distinct_lines
            (hlines.trans site.second.lineOfEdge_upper_eq_lower))
    · rcases firstCases with h | h <;> rcases secondCases with h' | h'
      · exact h.trans h'.symm
      · exact False.elim (hfirstParts.1 (h.trans chosenSecond.1.symm))
      · exact False.elim (hsecondParts.1 (h'.trans chosenSecond.1.symm))
      · exact h.trans h'.symm

private theorem nodup_map_erase_transition
    {incoming top lower upper : source.Edge} {start : source.Atom}
    (walk : source.LineTraversal incoming start top)
    (hnodup : walk.edges.Nodup)
    (htransition : (lower, site.atom, upper) ∈ walk.transitions) :
    ((walk.edges.erase lower).map raw.edgeMap).Nodup := by
  apply List.Nodup.map_on
  · intro first hfirst second hsecond hmaps
    exact edgeMap_injective_on_erase_transition raw walk hnodup htransition
      hfirst hsecond hmaps
  · exact hnodup.erase lower

private theorem toFinset_map_erase_transition
    {incoming top lower upper : source.Edge} {start : source.Atom}
    (walk : source.LineTraversal incoming start top)
    (hnodup : walk.edges.Nodup)
    (htransition : (lower, site.atom, upper) ∈ walk.transitions)
    (hmaps : raw.edgeMap upper = raw.edgeMap lower) :
    ((walk.edges.erase lower).map raw.edgeMap).toFinset =
      (walk.edges.map raw.edgeMap).toFinset := by
  have hlower := lower_mem_edges_of_mem_transitions walk htransition
  have hupper := upper_mem_edges_of_mem_transitions walk htransition
  have hne : upper ≠ lower := by
    rcases transition_eq_site_strand (site := site) walk htransition with
      chosenFirst | chosenSecond
    · rw [chosenFirst.1, chosenFirst.2]
      exact site.first_lower_ne_first_upper.symm
    · rw [chosenSecond.1, chosenSecond.2]
      exact site.second_lower_ne_second_upper.symm
  ext targetEdge
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨edge, hedge, rfl⟩
    exact ⟨edge, (hnodup.mem_erase_iff.mp hedge).2, rfl⟩
  · rintro ⟨edge, hedge, rfl⟩
    by_cases hedgeLower : edge = lower
    · subst edge
      refine ⟨upper, ?_, hmaps⟩
      exact hnodup.mem_erase_iff.mpr ⟨hne, hupper⟩
    · exact ⟨edge, hnodup.mem_erase_iff.mpr ⟨hedgeLower, hedge⟩, rfl⟩

private theorem nodup_filterMap_retainedAtomOption
    {incoming top : source.Edge} {start : source.Atom}
    (walk : source.LineTraversal incoming start top)
    (hnodup : walk.atoms.Nodup) :
    (walk.atoms.filterMap (raw.retainedAtomOption)).Nodup := by
  apply hnodup.filterMap
  intro first second target hfirst hsecond
  unfold retainedAtomOption at hfirst hsecond
  split at hfirst <;> split at hsecond <;> simp_all
  exact congrArg Subtype.val
    (raw.atomEquiv.injective (hfirst.trans hsecond.symm))

/-- Complete exact traversal transport for a source line different from both
strands through the deleted atom. -/
private theorem exists_exact_mapped_traversal_of_line_ne
    (hpath : source.LinePathWellFormed) (line : source.Line)
    {incoming top : source.Edge} {start : source.Atom}
    (walk : source.LineTraversal incoming start top)
    (hincoming : source.lineOfEdge incoming = line)
    (hfirst : source.lineOfEdge site.first.lower ≠ line)
    (hsecond : source.lineOfEdge site.second.lower ≠ line)
    (hnodupEdges : walk.edges.Nodup)
    (hnodupAtoms : walk.atoms.Nodup)
    (hexact : walk.edges.toFinset = source.edgesOfLine line) :
    ∃ (hatom : start ≠ site.atom)
        (targetWalk : raw.target.LineTraversal (raw.edgeMap incoming)
          (raw.atomEquiv ⟨start, hatom⟩) (raw.edgeMap top)),
      targetWalk.edges = walk.edges.map raw.edgeMap ∧
        targetWalk.atoms =
          walk.atoms.filterMap (raw.retainedAtomOption) ∧
        targetWalk.edges.Nodup ∧
        targetWalk.atoms.Nodup ∧
        targetWalk.edges.toFinset =
          raw.target.edgesOfLine (raw.lineEquiv line) := by
  have hfirstIncoming : source.lineOfEdge site.first.lower ≠
      source.lineOfEdge incoming := by
    intro heq
    exact hfirst (heq.trans hincoming)
  have hsecondIncoming : source.lineOfEdge site.second.lower ≠
      source.lineOfEdge incoming := by
    intro heq
    exact hsecond (heq.trans hincoming)
  have haway : site.atom ∉ walk.atoms :=
    site_not_mem_atoms_of_line_ne (site := site) walk
      hfirstIncoming hsecondIncoming
  have hatom : start ≠ site.atom := by
    intro heq
    exact haway (by simpa [heq] using walk.current_mem_atoms)
  obtain ⟨targetWalk, htargetEdges, htargetAtoms⟩ :=
    raw.exists_mapLineTraversal_of_site_not_mem hpath walk hatom haway
  refine ⟨hatom, targetWalk, htargetEdges, htargetAtoms, ?_, ?_, ?_⟩
  · rw [htargetEdges]
    exact raw.nodup_map_edges_of_line_ne walk hnodupEdges
      hfirstIncoming hsecondIncoming
  · rw [htargetAtoms]
    exact raw.nodup_filterMap_retainedAtomOption walk hnodupAtoms
  · rw [htargetEdges]
    exact raw.map_traversal_edges_toFinset line walk hexact

/-! ## Line ends from the explicit endpoint transport -/

/-- Restrict the supplied global bottom-end equivalence to one transported
particle-line fiber. -/
private def bottomEndsOfLineEquiv
    (ends : raw.EndTransport) (line : source.Line) :
    {edge // edge ∈ source.bottomEndsOfLine line} ≃
      {edge // edge ∈
        raw.target.bottomEndsOfLine (raw.lineEquiv line)} where
  toFun edge := by
    let sourceEnd : source.BottomEnd := ⟨edge.1,
      (source.mem_bottomEndsOfLine line edge.1).mp edge.2 |>.1⟩
    refine ⟨(ends.bottomEndEquiv sourceEnd).1, ?_⟩
    apply (raw.target.mem_bottomEndsOfLine (raw.lineEquiv line) _).mpr
    refine ⟨(ends.bottomEndEquiv sourceEnd).2, ?_⟩
    rw [ends.bottomEndEquiv_edge sourceEnd, raw.lineOfEdge_map]
    exact congrArg raw.lineEquiv
      ((source.mem_bottomEndsOfLine line edge.1).mp edge.2 |>.2)
  invFun edge := by
    let targetEnd : raw.target.BottomEnd := ⟨edge.1,
      (raw.target.mem_bottomEndsOfLine (raw.lineEquiv line) edge.1).mp
        edge.2 |>.1⟩
    let sourceEnd : source.BottomEnd := ends.bottomEndEquiv.symm targetEnd
    refine ⟨sourceEnd.1, ?_⟩
    apply (source.mem_bottomEndsOfLine line sourceEnd.1).mpr
    refine ⟨sourceEnd.2, ?_⟩
    apply raw.lineEquiv.injective
    calc
      raw.lineEquiv (source.lineOfEdge sourceEnd.1) =
          raw.target.lineOfEdge (raw.edgeMap sourceEnd.1) :=
        (raw.lineOfEdge_map sourceEnd.1).symm
      _ = raw.target.lineOfEdge (ends.bottomEndEquiv sourceEnd).1 := by
        rw [ends.bottomEndEquiv_edge]
      _ = raw.target.lineOfEdge targetEnd.1 := by
        rw [ends.bottomEndEquiv.apply_symm_apply targetEnd]
      _ = raw.lineEquiv line :=
        (raw.target.mem_bottomEndsOfLine (raw.lineEquiv line) edge.1).mp
          edge.2 |>.2
  left_inv edge := by
    apply Subtype.ext
    change (ends.bottomEndEquiv.symm (ends.bottomEndEquiv _)).1 = edge.1
    simp
  right_inv edge := by
    apply Subtype.ext
    change (ends.bottomEndEquiv (ends.bottomEndEquiv.symm _)).1 = edge.1
    simp

/-- Restrict the supplied global top-end equivalence to one transported
particle-line fiber. -/
private def topEndsOfLineEquiv
    (ends : raw.EndTransport) (line : source.Line) :
    {edge // edge ∈ source.topEndsOfLine line} ≃
      {edge // edge ∈ raw.target.topEndsOfLine (raw.lineEquiv line)} where
  toFun edge := by
    let sourceEnd : source.TopEnd := ⟨edge.1,
      (source.mem_topEndsOfLine line edge.1).mp edge.2 |>.1⟩
    refine ⟨(ends.topEndEquiv sourceEnd).1, ?_⟩
    apply (raw.target.mem_topEndsOfLine (raw.lineEquiv line) _).mpr
    refine ⟨(ends.topEndEquiv sourceEnd).2, ?_⟩
    rw [ends.topEndEquiv_edge sourceEnd, raw.lineOfEdge_map]
    exact congrArg raw.lineEquiv
      ((source.mem_topEndsOfLine line edge.1).mp edge.2 |>.2)
  invFun edge := by
    let targetEnd : raw.target.TopEnd := ⟨edge.1,
      (raw.target.mem_topEndsOfLine (raw.lineEquiv line) edge.1).mp
        edge.2 |>.1⟩
    let sourceEnd : source.TopEnd := ends.topEndEquiv.symm targetEnd
    refine ⟨sourceEnd.1, ?_⟩
    apply (source.mem_topEndsOfLine line sourceEnd.1).mpr
    refine ⟨sourceEnd.2, ?_⟩
    apply raw.lineEquiv.injective
    calc
      raw.lineEquiv (source.lineOfEdge sourceEnd.1) =
          raw.target.lineOfEdge (raw.edgeMap sourceEnd.1) :=
        (raw.lineOfEdge_map sourceEnd.1).symm
      _ = raw.target.lineOfEdge (ends.topEndEquiv sourceEnd).1 := by
        rw [ends.topEndEquiv_edge]
      _ = raw.target.lineOfEdge targetEnd.1 := by
        rw [ends.topEndEquiv.apply_symm_apply targetEnd]
      _ = raw.lineEquiv line :=
        (raw.target.mem_topEndsOfLine (raw.lineEquiv line) edge.1).mp
          edge.2 |>.2
  left_inv edge := by
    apply Subtype.ext
    change (ends.topEndEquiv.symm (ends.topEndEquiv _)).1 = edge.1
    simp
  right_inv edge := by
    apply Subtype.ext
    change (ends.topEndEquiv (ends.topEndEquiv.symm _)).1 = edge.1
    simp

/-- The explicit endpoint transport and source line-end uniqueness imply
target line-end uniqueness on every transported line. -/
private theorem lineEndWellFormed
    (hsource : source.LineEndWellFormed) (ends : raw.EndTransport) :
    raw.target.LineEndWellFormed where
  bottomEnd_card targetLine := by
    let line := raw.lineEquiv.symm targetLine
    have hline : raw.lineEquiv line = targetLine :=
      raw.lineEquiv.apply_symm_apply targetLine
    rw [← hline]
    calc
      (raw.target.bottomEndsOfLine (raw.lineEquiv line)).card =
          (source.bottomEndsOfLine line).card := by
        simpa only [Fintype.card_coe] using
          (Fintype.card_congr (raw.bottomEndsOfLineEquiv ends line)).symm
      _ = 1 := hsource.bottomEnd_card line
  topEnd_card targetLine := by
    let line := raw.lineEquiv.symm targetLine
    have hline : raw.lineEquiv line = targetLine :=
      raw.lineEquiv.apply_symm_apply targetLine
    rw [← hline]
    calc
      (raw.target.topEndsOfLine (raw.lineEquiv line)).card =
          (source.topEndsOfLine line).card := by
        simpa only [Fintype.card_coe] using
          (Fintype.card_congr (raw.topEndsOfLineEquiv ends line)).symm
      _ = 1 := hsource.topEnd_card line

private theorem bottomEndOf_lineEquiv_eq_edgeMap
    (hsource : source.LineEndWellFormed) (ends : raw.EndTransport)
    (line : source.Line) :
    ((raw.lineEndWellFormed hsource ends).bottomEndOf
        (raw.lineEquiv line)).1 =
      raw.edgeMap (hsource.bottomEndOf line).1 := by
  let sourceEnd := hsource.bottomEndOf line
  let targetEnd := ends.bottomEndEquiv sourceEnd
  have howner : raw.target.lineOfEdge targetEnd.1 = raw.lineEquiv line := by
    rw [ends.bottomEndEquiv_edge sourceEnd, raw.lineOfEdge_map]
    exact congrArg raw.lineEquiv (hsource.lineOfEdge_bottomEndOf line)
  calc
    ((raw.lineEndWellFormed hsource ends).bottomEndOf
          (raw.lineEquiv line)).1 =
        ((raw.lineEndWellFormed hsource ends).bottomEndOf
          (raw.target.lineOfEdge targetEnd.1)).1 := by rw [howner]
    _ = targetEnd.1 := congrArg Subtype.val
      ((raw.lineEndWellFormed hsource ends).bottomEndOf_lineOfEdge targetEnd)
    _ = raw.edgeMap (hsource.bottomEndOf line).1 :=
      ends.bottomEndEquiv_edge sourceEnd

private theorem topEndOf_lineEquiv_eq_edgeMap
    (hsource : source.LineEndWellFormed) (ends : raw.EndTransport)
    (line : source.Line) :
    ((raw.lineEndWellFormed hsource ends).topEndOf
        (raw.lineEquiv line)).1 =
      raw.edgeMap (hsource.topEndOf line).1 := by
  let sourceEnd := hsource.topEndOf line
  let targetEnd := ends.topEndEquiv sourceEnd
  have howner : raw.target.lineOfEdge targetEnd.1 = raw.lineEquiv line := by
    rw [ends.topEndEquiv_edge sourceEnd, raw.lineOfEdge_map]
    exact congrArg raw.lineEquiv (hsource.lineOfEdge_topEndOf line)
  calc
    ((raw.lineEndWellFormed hsource ends).topEndOf
          (raw.lineEquiv line)).1 =
        ((raw.lineEndWellFormed hsource ends).topEndOf
          (raw.target.lineOfEdge targetEnd.1)).1 := by rw [howner]
    _ = targetEnd.1 := congrArg Subtype.val
      ((raw.lineEndWellFormed hsource ends).topEndOf_lineOfEdge targetEnd)
    _ = raw.edgeMap (hsource.topEndOf line).1 :=
      ends.topEndEquiv_edge sourceEnd

/-! ## Assembly of transported line paths -/

private theorem incoming_ne_top_of_edges_nodup
    {M : RawIncidence} {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top)
    (hnodup : walk.edges.Nodup) : incoming ≠ top := by
  cases walk with
  | finish => simpa using hnodup
  | step serial parentVia rest =>
      have hparts : incoming ∉ rest.edges ∧ rest.edges.Nodup := by
        simpa only [RawIncidence.LineTraversal.edges, List.nodup_cons] using
          hnodup
      exact fun heq => hparts.1 (heq ▸ rest.top_mem_edges)

/-- A nodup target traversal between the transported chosen ends supplies the
nonempty alternative of the target line-path predicate.  Endpoint
nonemptiness follows internally: an empty chosen end would identify the two
endpoint edges, contradicting edge nodup. -/
private theorem formsOrientedLinePath_of_targetTraversal
    (hsource : source.LineEndWellFormed) (ends : raw.EndTransport)
    (line : source.Line) {start : raw.target.Atom}
    (walk : raw.target.LineTraversal
      (raw.edgeMap (hsource.bottomEndOf line).1) start
      (raw.edgeMap (hsource.topEndOf line).1))
    (hnodupEdges : walk.edges.Nodup) (hnodupAtoms : walk.atoms.Nodup)
    (hexact : walk.edges.toFinset =
      raw.target.edgesOfLine (raw.lineEquiv line)) :
    raw.target.FormsOrientedLinePath
      (raw.lineEndWellFormed hsource ends) (raw.lineEquiv line) := by
  let targetEnds := raw.lineEndWellFormed hsource ends
  have hbottom := raw.bottomEndOf_lineEquiv_eq_edgeMap hsource ends line
  have htop := raw.topEndOf_lineEquiv_eq_edgeMap hsource ends line
  have hendNe := incoming_ne_top_of_edges_nodup walk hnodupEdges
  have hbottomNonempty :
      raw.target.edgeForm (raw.edgeMap (hsource.bottomEndOf line).1) ≠
        .emptyEnd := by
    intro hempty
    apply hendNe
    calc
      raw.edgeMap (hsource.bottomEndOf line).1 =
          (targetEnds.bottomEndOf (raw.lineEquiv line)).1 := hbottom.symm
      _ = (targetEnds.topEndOf (raw.lineEquiv line)).1 :=
        targetEnds.bottomEndOf_eq_topEndOf_of_emptyEnd
          (raw.lineEquiv line) (by simpa [targetEnds, hbottom] using hempty)
      _ = raw.edgeMap (hsource.topEndOf line).1 := htop
  have htopNonempty :
      raw.target.edgeForm (raw.edgeMap (hsource.topEndOf line).1) ≠
        .emptyEnd := by
    intro hempty
    apply hendNe
    symm
    calc
      raw.edgeMap (hsource.topEndOf line).1 =
          (targetEnds.topEndOf (raw.lineEquiv line)).1 := htop.symm
      _ = (targetEnds.bottomEndOf (raw.lineEquiv line)).1 :=
        targetEnds.topEndOf_eq_bottomEndOf_of_emptyEnd
          (raw.lineEquiv line) (by simpa [targetEnds, htop] using hempty)
      _ = raw.edgeMap (hsource.bottomEndOf line).1 := hbottom
  unfold RawIncidence.FormsOrientedLinePath
  rw [hbottom, htop]
  exact Or.inr ⟨hbottomNonempty, htopNonempty, start, walk,
    hnodupEdges, hnodupAtoms, hexact⟩

/-- A source empty line maps to the target empty-line alternative. -/
private theorem formsOrientedLinePath_empty_of_source_empty
    (hpath : source.LinePathWellFormed) (ends : raw.EndTransport)
    (line : source.Line)
    (hempty : source.edgeForm (hpath.lineEnds.bottomEndOf line).1 =
      .emptyEnd)
    (hsourceFiber : source.edgesOfLine line =
      {(hpath.lineEnds.bottomEndOf line).1}) :
    raw.target.FormsOrientedLinePath
      (raw.lineEndWellFormed hpath.lineEnds ends) (raw.lineEquiv line) := by
  let bottom := (hpath.lineEnds.bottomEndOf line).1
  have hemptyBottom : source.edgeForm bottom = .emptyEnd := hempty
  have hretained : bottom ∉ site.removedEdges := by
    intro hremoved
    rcases (site.mem_removedEdges_iff bottom).mp hremoved with
      h | h | h | h
    · exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hemptyBottom site.atom .bottom
        (h.symm ▸ site.first.serial.1)
    · exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hemptyBottom site.atom .top
        (h.symm ▸ site.first.serial.2.1)
    · exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hemptyBottom site.atom .bottom
        (h.symm ▸ site.second.serial.1)
    · exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hemptyBottom site.atom .top
        (h.symm ▸ site.second.serial.2.1)
  have hbottom := raw.bottomEndOf_lineEquiv_eq_edgeMap hpath.lineEnds ends line
  unfold RawIncidence.FormsOrientedLinePath
  rw [hbottom]
  apply Or.inl
  constructor
  · exact (raw.survivingEdgeForm_map ⟨bottom, hretained⟩).trans hemptyBottom
  · rw [raw.edgesOfLine_lineEquiv_eq_image, hsourceFiber]
    simp

/-- If the two source endpoint edges are precisely one splice pair, their
target line is the one-edge empty line. -/
private theorem formsOrientedLinePath_empty_of_finish_splice
    (hpath : source.LinePathWellFormed) (ends : raw.EndTransport)
    (line : source.Line) {lower upper : source.Edge}
    (hbottom : (hpath.lineEnds.bottomEndOf line).1 = lower)
    (htop : (hpath.lineEnds.topEndOf line).1 = upper)
    (hsourceFiber : source.edgesOfLine line = {lower, upper})
    (hmaps : raw.edgeMap upper = raw.edgeMap lower)
    (splice : OSpliceEdgeForms
      (source.edgeForm lower) (source.edgeForm upper)
      (raw.target.edgeForm (raw.edgeMap lower))) :
    raw.target.FormsOrientedLinePath
      (raw.lineEndWellFormed hpath.lineEnds ends) (raw.lineEquiv line) := by
  have hresultEmpty :
      raw.target.edgeForm (raw.edgeMap lower) = .emptyEnd := by
    rcases splice.exact_cases with
      bondBond | bondFree | freeBond | freeFree
    · have hnot : ¬ source.IsBottomEnd lower := by
        rw [source.isBottomEnd_iff]
        simp [bondBond.1]
      exact False.elim (hnot (hbottom ▸ (hpath.lineEnds.bottomEndOf line).2))
    · have hnot : ¬ source.IsBottomEnd lower := by
        rw [source.isBottomEnd_iff]
        simp [bondFree.1]
      exact False.elim (hnot (hbottom ▸ (hpath.lineEnds.bottomEndOf line).2))
    · have hnot : ¬ source.IsTopEnd upper := by
        rw [source.isTopEnd_iff]
        simp [freeBond.2.1]
      exact False.elim (hnot (htop ▸ (hpath.lineEnds.topEndOf line).2))
    · exact freeFree.2.2
  have hbottomMap :=
    raw.bottomEndOf_lineEquiv_eq_edgeMap hpath.lineEnds ends line
  unfold RawIncidence.FormsOrientedLinePath
  rw [hbottomMap, hbottom]
  apply Or.inl
  constructor
  · exact hresultEmpty
  · rw [raw.edgesOfLine_lineEquiv_eq_image, hsourceFiber]
    ext targetEdge
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨sourceEdge, hsourceEdge, rfl⟩
      rcases hsourceEdge with rfl | rfl
      · rfl
      · exact hmaps
    · intro htarget
      exact ⟨lower, Or.inl rfl, htarget.symm⟩

/-- The edge-only output of traversal contraction forces the source traversal
to be a single `finish`; the preceding splice lemma then supplies the target
empty-line alternative. -/
private theorem formsOrientedLinePath_of_edge_only_contraction
    (hpath : source.LinePathWellFormed) (ends : raw.EndTransport)
    (line : source.Line) {lower upper : source.Edge} {start : source.Atom}
    (walk : source.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start
      (hpath.lineEnds.topEndOf line).1)
    (hnodupEdges : walk.edges.Nodup)
    (hexact : walk.edges.toFinset = source.edgesOfLine line)
    (htransition : (lower, site.atom, upper) ∈ walk.transitions)
    (hmaps : raw.edgeMap upper = raw.edgeMap lower)
    (splice : OSpliceEdgeForms
      (source.edgeForm lower) (source.edgeForm upper)
      (raw.target.edgeForm (raw.edgeMap lower)))
    (hedgeOnly : (walk.edges.erase lower).map raw.edgeMap =
      [raw.edgeMap (hpath.lineEnds.topEndOf line).1]) :
    raw.target.FormsOrientedLinePath
      (raw.lineEndWellFormed hpath.lineEnds ends) (raw.lineEquiv line) := by
  have hlowerMem : lower ∈ walk.edges :=
    lower_mem_edges_of_mem_transitions walk htransition
  have hlenErase : (walk.edges.erase lower).length = 1 := by
    have hlen := congrArg List.length hedgeOnly
    simpa only [List.length_map, List.length_singleton] using hlen
  have hlenWalk : walk.edges.length = 2 := by
    have hlen := List.length_erase_add_one hlowerMem
    omega
  have hlenAtoms : walk.atoms.length = 1 := by
    have hlength := walk.length_edges_eq_length_atoms_add_one
    omega
  cases walk with
  | @finish incoming top start serial =>
      simp only [RawIncidence.LineTraversal.transitions,
        List.mem_singleton, Prod.mk.injEq] at htransition
      rcases htransition with ⟨rfl, _, rfl⟩
      have hsourceFiber : source.edgesOfLine line =
          {(hpath.lineEnds.bottomEndOf line).1,
            (hpath.lineEnds.topEndOf line).1} := by
        rw [← hexact]
        simp
      exact raw.formsOrientedLinePath_empty_of_finish_splice hpath ends line
        rfl rfl hsourceFiber hmaps splice
  | @step incoming bond top child parent serial parentVia rest =>
      obtain ⟨tail, htail⟩ := rest.exists_atoms_tail
      simp only [RawIncidence.LineTraversal.atoms, htail,
        List.length_cons] at hlenAtoms
      omega

/-- Contracting a specified site transition yields either the one-edge empty
target line or a nodup exact target traversal. -/
private theorem formsOrientedLinePath_of_site_transition
    (hpath : source.LinePathWellFormed) (ends : raw.EndTransport)
    (line : source.Line) {lower upper : source.Edge} {start : source.Atom}
    (walk : source.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start
      (hpath.lineEnds.topEndOf line).1)
    (hnodupEdges : walk.edges.Nodup)
    (hnodupAtoms : walk.atoms.Nodup)
    (hexact : walk.edges.toFinset = source.edgesOfLine line)
    (htransition : (lower, site.atom, upper) ∈ walk.transitions)
    (hmaps : raw.edgeMap upper = raw.edgeMap lower)
    (splice : OSpliceEdgeForms
      (source.edgeForm lower) (source.edgeForm upper)
      (raw.target.edgeForm (raw.edgeMap lower))) :
    raw.target.FormsOrientedLinePath
      (raw.lineEndWellFormed hpath.lineEnds ends) (raw.lineEquiv line) := by
  have hcontract := raw.contractLineTraversalAtTransition_exists hpath
    hmaps splice walk hnodupEdges hnodupAtoms htransition
  rcases hcontract.1 with hedgeOnly | htarget
  · exact raw.formsOrientedLinePath_of_edge_only_contraction hpath ends line
      walk hnodupEdges hexact htransition hmaps splice hedgeOnly.2.2.1
  · obtain ⟨targetStart, targetWalk, htargetEdges, htargetAtoms⟩ := htarget
    have htargetNodupEdges : targetWalk.edges.Nodup := by
      rw [htargetEdges]
      exact raw.nodup_map_erase_transition walk hnodupEdges htransition
    have htargetNodupAtoms : targetWalk.atoms.Nodup := by
      rw [htargetAtoms]
      exact raw.nodup_filterMap_retainedAtomOption walk hnodupAtoms
    have htargetExact : targetWalk.edges.toFinset =
        raw.target.edgesOfLine (raw.lineEquiv line) := by
      rw [htargetEdges]
      calc
        ((walk.edges.erase lower).map raw.edgeMap).toFinset =
            (walk.edges.map raw.edgeMap).toFinset :=
          raw.toFinset_map_erase_transition walk hnodupEdges htransition hmaps
        _ = raw.target.edgesOfLine (raw.lineEquiv line) :=
          raw.map_traversal_edges_toFinset line walk hexact
    exact raw.formsOrientedLinePath_of_targetTraversal hpath.lineEnds ends
      line targetWalk htargetNodupEdges htargetNodupAtoms htargetExact

/-- Transport the nonempty source alternative, classifying the line as the
first deleted strand, the second deleted strand, or a site-free line. -/
private theorem formsOrientedLinePath_of_source_nonempty
    (hpath : source.LinePathWellFormed) (ends : raw.EndTransport)
    (line : source.Line)
    (hbottom : source.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠
      .emptyEnd)
    (htop : source.edgeForm (hpath.lineEnds.topEndOf line).1 ≠ .emptyEnd)
    {start : source.Atom}
    (walk : source.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start
      (hpath.lineEnds.topEndOf line).1)
    (hnodupEdges : walk.edges.Nodup)
    (hnodupAtoms : walk.atoms.Nodup)
    (hexact : walk.edges.toFinset = source.edgesOfLine line) :
    raw.target.FormsOrientedLinePath
      (raw.lineEndWellFormed hpath.lineEnds ends) (raw.lineEquiv line) := by
  by_cases hfirst : source.lineOfEdge site.first.lower = line
  · have hfirstUpper : source.lineOfEdge site.first.upper = line :=
      site.first.serial.2.2.symm.trans hfirst
    have htransition := hpath.mem_transitions_of_serialAt line hbottom htop
      walk hnodupAtoms hexact hfirst hfirstUpper site.first.serial
    have hmaps : raw.edgeMap site.first.upper =
        raw.edgeMap site.first.lower :=
      raw.edgeMap_first_upper.trans raw.edgeMap_first_lower.symm
    have hsplice : OSpliceEdgeForms
        (source.edgeForm site.first.lower)
        (source.edgeForm site.first.upper)
        (raw.target.edgeForm (raw.edgeMap site.first.lower)) := by
      simpa only [raw.edgeMap_first_lower] using raw.firstReplacementForm
    exact raw.formsOrientedLinePath_of_site_transition hpath ends line walk
      hnodupEdges hnodupAtoms hexact htransition hmaps hsplice
  · by_cases hsecond : source.lineOfEdge site.second.lower = line
    · have hsecondUpper : source.lineOfEdge site.second.upper = line :=
        site.second.serial.2.2.symm.trans hsecond
      have htransition := hpath.mem_transitions_of_serialAt line hbottom htop
        walk hnodupAtoms hexact hsecond hsecondUpper site.second.serial
      have hmaps : raw.edgeMap site.second.upper =
          raw.edgeMap site.second.lower :=
        raw.edgeMap_second_upper.trans raw.edgeMap_second_lower.symm
      have hsplice : OSpliceEdgeForms
          (source.edgeForm site.second.lower)
          (source.edgeForm site.second.upper)
          (raw.target.edgeForm (raw.edgeMap site.second.lower)) := by
        simpa only [raw.edgeMap_second_lower] using raw.secondReplacementForm
      exact raw.formsOrientedLinePath_of_site_transition hpath ends line walk
        hnodupEdges hnodupAtoms hexact htransition hmaps hsplice
    · obtain ⟨hatom, targetWalk, _, _, htargetNodupEdges,
          htargetNodupAtoms, htargetExact⟩ :=
        raw.exists_exact_mapped_traversal_of_line_ne hpath line walk
          (hpath.lineEnds.lineOfEdge_bottomEndOf line) hfirst hsecond
          hnodupEdges hnodupAtoms hexact
      exact raw.formsOrientedLinePath_of_targetTraversal hpath.lineEnds ends
        line targetWalk htargetNodupEdges htargetNodupAtoms htargetExact

/-- Every transported target line has the exact empty or nonempty oriented
path description. -/
private theorem formsOrientedLinePath
    (hpath : source.LinePathWellFormed) (ends : raw.EndTransport)
    (line : source.Line) :
    raw.target.FormsOrientedLinePath
      (raw.lineEndWellFormed hpath.lineEnds ends) (raw.lineEquiv line) := by
  rcases hpath.formsOrientedLinePath line with hempty | hnonempty
  · exact raw.formsOrientedLinePath_empty_of_source_empty hpath ends line
      hempty.1 hempty.2
  · obtain ⟨hbottom, htop, start, walk, hnodupEdges,
      hnodupAtoms, hexact⟩ := hnonempty
    exact raw.formsOrientedLinePath_of_source_nonempty hpath ends line
      hbottom htop walk hnodupEdges hnodupAtoms hexact

/-- Exact raw O-deletion preserves the complete particle-line path
certificate when source paths and exact endpoint transport are supplied. -/
theorem linePathWellFormed
    (hpath : source.LinePathWellFormed) (ends : raw.EndTransport) :
    raw.target.LinePathWellFormed where
  bondOrientation := raw.bondOrientation hpath
  nonemptyEndArity := raw.nonemptyEndsHaveOnePort hpath
  emptyEndArity := raw.emptyEndsHaveNoPorts hpath
  lineEnds := raw.lineEndWellFormed hpath.lineEnds ends
  formsPath targetLine := by
    let line := raw.lineEquiv.symm targetLine
    have hline : raw.lineEquiv line = targetLine :=
      raw.lineEquiv.apply_symm_apply targetLine
    rw [← hline]
    exact raw.formsOrientedLinePath hpath ends line

end ODeletionRawIncidenceAtSiteResult

/-- The canonical raw target of every admissible O-deletion site preserves
the complete particle-line path certificate. -/
theorem canonicalODeletionRawIncidenceAtSiteResultOfAdmissible_linePathWellFormed
    {source : MoleculeData} (hsource : source.WellFormed)
    (site : ODeletionSite source.incidence)
    (admissible : site.SpliceAdmissible) :
    let raw := canonicalODeletionRawIncidenceAtSiteResultOfAdmissible
      site admissible
    raw.target.LinePathWellFormed := by
  let raw := canonicalODeletionRawIncidenceAtSiteResultOfAdmissible
    site admissible
  exact raw.linePathWellFormed hsource.linePathWellFormed
    (raw.endTransportOfWellFormed hsource)

end

end Boltzmann.Molecule
