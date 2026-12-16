module

public import Boltzmann.Estimates.Prop97ODeletionSeesAtom
public import Boltzmann.Molecule.Cutting.CutComponent

/-!
# Whole-pair port geometry through an actual O deletion

The pair is cut from the whole original molecule. After fixing its first
atom, the original ambient set is still `univ.erase first`; it includes the
deleted O atom. Segment membership of the fixed retained atom determines
brokenness, while directed visibility determines continuation on the free
piece. A bond/free splice preserves outer port form rather than edge form.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

private theorem retained_strand_outerForm
    {source target : MoleculeData} (deletion : ODeletion source target)
    (port : RetainedODeletionPort deletion.site)
    (strand : OStrandAt source.incidence deletion.site.atom)
    (replacement : target.incidence.Edge)
    (lowerMap : deletion.edgeMap strand.lower = replacement)
    (upperMap : deletion.edgeMap strand.upper = replacement)
    (splice : OSpliceEdgeForms (source.incidence.edgeForm strand.lower)
      (source.incidence.edgeForm strand.upper) (target.incidence.edgeForm replacement))
    (member : source.incidence.portEdge port.val ∈ strand.edges) :
    CutComponent.outerForm target.incidence (deletion.portEquiv port) =
      CutComponent.outerForm source.incidence port.val := by
  have edgeCases : source.incidence.portEdge port.val = strand.lower ∨
      source.incidence.portEdge port.val = strand.upper := by
    simpa only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton] using member
  have originalNotFree : source.incidence.edgeForm (source.incidence.portEdge port.val) ≠
      .nonemptyEnd .free := by
    intro free
    rcases edgeCases with lower | upper
    · have atDeleted : source.incidence.EdgeAtAtomOnSide deletion.site.atom .bottom
          (source.incidence.portEdge port.val) := by
        simpa only [lower] using strand.serial.1
      exact port.property (source.incidence.eq_of_edgeAtAtomOnSide_nonemptyEnd
        deletion.sourceWellFormed.linePathWellFormed free rfl atDeleted).1.symm
    · have atDeleted : source.incidence.EdgeAtAtomOnSide deletion.site.atom .top
          (source.incidence.portEdge port.val) := by
        simpa only [upper] using strand.serial.2.1
      exact port.property (source.incidence.eq_of_edgeAtAtomOnSide_nonemptyEnd
        deletion.sourceWellFormed.linePathWellFormed free rfl atDeleted).1.symm
  have mappedEdge : target.incidence.portEdge (deletion.portEquiv port) = replacement := by
    rw [deletion.portEdge_map]
    rcases edgeCases with lower | upper
    · exact (congrArg deletion.edgeMap lower).trans lowerMap
    · exact (congrArg deletion.edgeMap upper).trans upperMap
  have originalBond : source.incidence.edgeForm (source.incidence.portEdge port.val) = .bond := by
    rcases splice.exact_cases with bothBond | bondFree | freeBond | bothFree
    · rcases edgeCases with lower | upper
      · exact (congrArg source.incidence.edgeForm lower).trans bothBond.1
      · exact (congrArg source.incidence.edgeForm upper).trans bothBond.2.1
    · rcases edgeCases with lower | upper
      · exact (congrArg source.incidence.edgeForm lower).trans bondFree.1
      · exact False.elim (originalNotFree
          ((congrArg source.incidence.edgeForm upper).trans bondFree.2.1))
    · rcases edgeCases with lower | upper
      · exact False.elim (originalNotFree
          ((congrArg source.incidence.edgeForm lower).trans freeBond.1))
      · exact (congrArg source.incidence.edgeForm upper).trans freeBond.2.1
    · rcases edgeCases with lower | upper
      · exact False.elim (originalNotFree
          ((congrArg source.incidence.edgeForm lower).trans bothFree.1))
      · exact False.elim (originalNotFree
          ((congrArg source.incidence.edgeForm upper).trans bothFree.2.1))
  have mappedNotEmpty := target.incidence.edgeForm_portEdge_ne_emptyEnd
    deletion.targetWellFormed.linePathWellFormed (deletion.portEquiv port)
  have result : target.incidence.edgeForm replacement = .bond ∨
      target.incidence.edgeForm replacement = .nonemptyEnd .free := by
    rcases splice.exact_cases with bothBond | bondFree | freeBond | bothFree
    · exact Or.inl bothBond.2.2
    · exact Or.inr bondFree.2.2
    · exact Or.inr freeBond.2.2
    · exact False.elim (mappedNotEmpty ((congrArg target.incidence.edgeForm mappedEdge).trans
        bothFree.2.2))
  rcases result with bond | free
  · simp only [CutComponent.outerForm, mappedEdge, originalBond, bond]
  · simp only [CutComponent.outerForm, mappedEdge, originalBond, free]

/-- The same retained port keeps its outer form across all actual splice cases. -/
theorem q97_oDeletion_outerForm
    {source target : MoleculeData} (deletion : ODeletion source target)
    (port : RetainedODeletionPort deletion.site) :
    CutComponent.outerForm target.incidence (deletion.portEquiv port) =
      CutComponent.outerForm source.incidence port.val := by
  by_cases removed : source.incidence.portEdge port.val ∈ deletion.site.removedEdges
  · rcases (deletion.site.mem_removedEdges_iff _).mp removed with firstLower | firstUpper |
        secondLower | secondUpper
    · exact retained_strand_outerForm deletion port deletion.site.first deletion.firstReplacement
        deletion.edgeMap_first_lower deletion.edgeMap_first_upper deletion.firstReplacementForm
        (by simp [OStrandAt.edges, firstLower])
    · exact retained_strand_outerForm deletion port deletion.site.first deletion.firstReplacement
        deletion.edgeMap_first_lower deletion.edgeMap_first_upper deletion.firstReplacementForm
        (by simp [OStrandAt.edges, firstUpper])
    · exact retained_strand_outerForm deletion port deletion.site.second deletion.secondReplacement
        deletion.edgeMap_second_lower deletion.edgeMap_second_upper deletion.secondReplacementForm
        (by simp [OStrandAt.edges, secondLower])
    · exact retained_strand_outerForm deletion port deletion.site.second deletion.secondReplacement
        deletion.edgeMap_second_lower deletion.edgeMap_second_upper deletion.secondReplacementForm
        (by simp [OStrandAt.edges, secondUpper])
  · unfold CutComponent.outerForm
    rw [deletion.portEdge_map, deletion.survivingEdgeForm_map
      ⟨source.incidence.portEdge port.val, removed⟩]

/-- A retained atom belongs to exactly the same original maximal ov-segment. -/
theorem q97_oDeletion_mem_segmentAtoms_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (edge : source.incidence.Edge) (atom : RetainedODeletionAtom deletion.site) :
    deletion.atomEquiv atom ∈ target.incidence.segmentAtoms (deletion.edgeMap edge) ↔
      atom.val ∈ source.incidence.segmentAtoms edge := by
  rw [target.incidence.mem_segmentAtoms, source.incidence.mem_segmentAtoms]
  constructor
  · rintro ⟨mappedPort, owner, same⟩
    let originalPort := deletion.portEquiv.symm mappedPort
    have portMap : deletion.portEquiv originalPort = mappedPort :=
      deletion.portEquiv.apply_symm_apply mappedPort
    have ownerMap : deletion.atomEquiv
        ⟨source.incidence.portAtom originalPort.val, originalPort.property⟩ =
        deletion.atomEquiv atom := by
      rw [← deletion.portAtom_map originalPort, portMap]
      exact owner
    have originalOwner : source.incidence.portAtom originalPort.val = atom.val :=
      congrArg Subtype.val (deletion.atomEquiv.injective ownerMap)
    refine ⟨originalPort.val, originalOwner,
      (deletion.sameMaximalOvSegment_map_iff _ _).mp ?_⟩
    rw [← deletion.portEdge_map originalPort, portMap]
    exact same
  · rintro ⟨originalPort, owner, same⟩
    have retained : source.incidence.portAtom originalPort ≠ deletion.site.atom :=
      fun deleted => atom.property (owner.symm.trans deleted)
    let port : RetainedODeletionPort deletion.site := ⟨originalPort, retained⟩
    refine ⟨deletion.portEquiv port, ?_, ?_⟩
    · rw [deletion.portAtom_map]
      exact congrArg deletion.atomEquiv (Subtype.ext owner)
    · rw [deletion.portEdge_map]
      exact (deletion.sameMaximalOvSegment_map_iff _ _).mpr same

private theorem retained_atom_ne_portAtom_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (port : RetainedODeletionPort deletion.site) (atom : RetainedODeletionAtom deletion.site) :
    deletion.atomEquiv atom ≠ target.incidence.portAtom (deletion.portEquiv port) ↔
      atom.val ≠ source.incidence.portAtom port.val := by
  rw [deletion.portAtom_map]
  constructor
  · intro different equal
    exact different (congrArg deletion.atomEquiv (Subtype.ext equal))
  · intro different equal
    exact different (congrArg Subtype.val (deletion.atomEquiv.injective equal))

private theorem retained_piece_continues_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (port : RetainedODeletionPort deletion.site)
    (original : source.incidence.CutComponent) (mapped : target.incidence.CutComponent)
    (atoms : Finset (RetainedODeletionAtom deletion.site)) :
    (mapped.piece (atoms.image deletion.atomEquiv)).Continues (deletion.portEquiv port) ↔
      (original.piece (atoms.image (fun atom => atom.val))).Continues port.val := by
  constructor
  · rintro ⟨mappedAtom, member, different, sees⟩
    obtain ⟨atom, inAtoms, rfl⟩ := Finset.mem_image.mp member
    exact ⟨atom.val, Finset.mem_image.mpr ⟨atom, inAtoms, rfl⟩,
      (retained_atom_ne_portAtom_iff deletion port atom).mp different,
      (q97_oDeletion_seesAtom_iff deletion port atom).mp sees⟩
  · rintro ⟨originalAtom, member, different, sees⟩
    obtain ⟨atom, inAtoms, rfl⟩ := Finset.mem_image.mp member
    exact ⟨deletion.atomEquiv atom, Finset.mem_image.mpr ⟨atom, inAtoms, rfl⟩,
      (retained_atom_ne_portAtom_iff deletion port atom).mpr different,
      (q97_oDeletion_seesAtom_iff deletion port atom).mpr sees⟩

private theorem retained_brokenForm
    {source target : MoleculeData} (deletion : ODeletion source target)
    (port : RetainedODeletionPort deletion.site) :
    CutComponent.brokenForm target.incidence (deletion.portEquiv port) =
      CutComponent.brokenForm source.incidence port.val := by
  unfold CutComponent.brokenForm
  rw [deletion.portAtom_map, deletion.atomKind_map, deletion.portSide_map]

private theorem retained_component_portForm
    {source target : MoleculeData} (deletion : ODeletion source target)
    (port : RetainedODeletionPort deletion.site)
    (original : source.incidence.CutComponent) (mapped : target.incidence.CutComponent)
    (dead : mapped.dead (target.incidence.portEdge (deletion.portEquiv port)) ↔
      original.dead (source.incidence.portEdge port.val))
    (continues : mapped.Continues (deletion.portEquiv port) ↔ original.Continues port.val) :
    mapped.portForm (deletion.portEquiv port) = original.portForm port.val := by
  unfold CutComponent.portForm
  rw [propext dead, propext continues, retained_brokenForm deletion port,
    q97_oDeletion_outerForm deletion port]

/-- The actual whole pair has the same port form on the original retained ports. -/
theorem q97_oDeletion_whole_pair_portForm
    {source target : MoleculeData} (deletion : ODeletion source target)
    (port : RetainedODeletionPort deletion.site)
    (first second : RetainedODeletionAtom deletion.site) :
    ((CutComponent.whole target.incidence).piece
      {deletion.atomEquiv first, deletion.atomEquiv second}).portForm (deletion.portEquiv port) =
    ((CutComponent.whole source.incidence).piece {first.val, second.val}).portForm port.val := by
  apply retained_component_portForm deletion port
  · change (¬ target.incidence.SegmentIntact Finset.univ _) ↔
      (¬ source.incidence.SegmentIntact Finset.univ _)
    constructor
    · intro impossible
      exact False.elim (impossible (target.incidence.segmentIntact_univ _))
    · intro impossible
      exact False.elim (impossible (source.incidence.segmentIntact_univ _))
  · simpa only [Finset.image_insert, Finset.image_singleton] using
      retained_piece_continues_iff deletion port (CutComponent.whole source.incidence)
        (CutComponent.whole target.incidence) {first, second}

private theorem segmentIntact_erase_univ_iff
    (M : RawIncidence) (atom : M.Atom) (edge : M.Edge) :
    M.SegmentIntact (Finset.univ.erase atom) edge ↔ atom ∉ M.segmentAtoms edge := by
  constructor
  · intro intact member
    exact (Finset.mem_erase.mp (intact member)).1 rfl
  · intro missing other member
    exact Finset.mem_erase.mpr ⟨fun equal => missing (equal ▸ member), Finset.mem_univ _⟩

/-- After fixing the first atom, the original ambient still contains the deleted O. -/
theorem q97_oDeletion_afterFix_singleton_portForm
    {source target : MoleculeData} (deletion : ODeletion source target)
    (port : RetainedODeletionPort deletion.site)
    (first second : RetainedODeletionAtom deletion.site) :
    ((CutComponent.remainderOf target.incidence (Finset.univ.erase (deletion.atomEquiv first))).piece
      {deletion.atomEquiv second}).portForm (deletion.portEquiv port) =
    ((CutComponent.remainderOf source.incidence (Finset.univ.erase first.val)).piece
      {second.val}).portForm port.val := by
  apply retained_component_portForm deletion port
  · change (¬ target.incidence.SegmentIntact (Finset.univ.erase (deletion.atomEquiv first)) _) ↔
      (¬ source.incidence.SegmentIntact (Finset.univ.erase first.val) _)
    rw [deletion.portEdge_map, segmentIntact_erase_univ_iff, segmentIntact_erase_univ_iff]
    exact not_congr (not_congr
      (q97_oDeletion_mem_segmentAtoms_iff deletion (source.incidence.portEdge port.val) first))
  · simpa only [Finset.image_singleton] using
      retained_piece_continues_iff deletion port
        (CutComponent.remainderOf source.incidence (Finset.univ.erase first.val))
        (CutComponent.remainderOf target.incidence (Finset.univ.erase (deletion.atomEquiv first)))
        {second}

/-- The same after-fixing singleton equality on the literal raw piece-port reader. -/
theorem q97_oDeletion_afterFix_singleton_piecePortForm
    {source target : MoleculeData} (deletion : ODeletion source target)
    (originalRegular : source.incidence.IsRegular) (mappedRegular : target.incidence.IsRegular)
    (port : RetainedODeletionPort deletion.site)
    (first second : RetainedODeletionAtom deletion.site)
    (owner : source.incidence.portAtom port.val = second.val) :
    target.incidence.piecePortForm (Finset.univ.erase (deletion.atomEquiv first))
      {deletion.atomEquiv second} (deletion.portEquiv port) =
    source.incidence.piecePortForm (Finset.univ.erase first.val) {second.val} port.val := by
  have mappedOwner : target.incidence.portAtom (deletion.portEquiv port) =
      deletion.atomEquiv second := by
    rw [deletion.portAtom_map]
    exact congrArg deletion.atomEquiv (Subtype.ext owner)
  rw [← CutComponent.piece_remainderOf_portForm target.incidence
      deletion.targetWellFormed.linePathWellFormed deletion.targetWellFormed.parentAcyclic
      mappedRegular (Finset.univ.erase (deletion.atomEquiv first)) {deletion.atomEquiv second}
      (p := deletion.portEquiv port) (by simp only [Finset.mem_singleton, mappedOwner]),
    ← CutComponent.piece_remainderOf_portForm source.incidence
      deletion.sourceWellFormed.linePathWellFormed deletion.sourceWellFormed.parentAcyclic
      originalRegular (Finset.univ.erase first.val) {second.val}
      (p := port.val) (by simp only [Finset.mem_singleton, owner])]
  exact q97_oDeletion_afterFix_singleton_portForm deletion port first second

end
end Boltzmann.HardSphere
