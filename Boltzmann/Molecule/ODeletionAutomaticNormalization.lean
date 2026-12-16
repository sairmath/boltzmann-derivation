module

public import Boltzmann.Molecule.ODeletionAtSiteExistence
public import Boltzmann.Molecule.DeletedClusterGraphComponents

/-!
# Automatic O-deletion normalization for full molecules

This module closes the structural part of paper Definitions 3.10--3.11 for
full, well-formed molecule data.  Every O-atom of a well-formed molecule
determines the two oriented serial strands required by an `ODeletionSite`,
after a classical choice of ordering for its two bottom ports.  The
construction follows those particle lines to the corresponding top edges and
proves that the resulting four edges and two lines are distinct.  No
naturality of the chosen ordering is claimed.

A site certificate does not by itself construct the target surgery data.
That existence is exactly the input `ODeletionAtSiteExistenceCriterion`, which
is kept here as a named premise; it is not open.
`oDeletionAtSiteExistenceCriterion_proved`
(`Molecule/ODeletionAtSiteCanonicalConstruction.lean`) proves it
unconditionally, and `Molecule/ODeletionCanonicalConsequences.lean` supplies
it to the theorem below.  Moreover, general `WellFormed` data may
contain fixed ends, while the current Definition 3.10 splice relation covers
only bonds and free ends.  The `IsFull` premise in the normalization theorem
therefore cannot be removed through the present splice API: it supplies
splice admissibility, is preserved by each deletion, and supports recursion
on the strictly decreasing number of O-atoms.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

private theorem serialAt_lower_ne_upper
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) {atom : M.Atom} {lower upper : M.Edge}
    (serial : M.SerialAt atom lower upper) : lower ≠ upper := by
  intro edges_eq
  subst upper
  cases edgeForm_eq : M.edgeForm lower with
  | bond =>
      have parent : M.Parent atom atom :=
        ⟨lower, edgeForm_eq, serial.1, serial.2.1⟩
      exact hacyclic.parent_ne parent rfl
  | nonemptyEnd status =>
      rcases (M.edgeAtAtomOnSide_iff atom .bottom lower).mp serial.1 with
        ⟨bottomPort, _bottomAtom, bottomSide, bottomEdge⟩
      rcases (M.edgeAtAtomOnSide_iff atom .top lower).mp serial.2.1 with
        ⟨topPort, _topAtom, topSide, topEdge⟩
      have edgeCard : (M.portsOfEdge lower).card = 1 :=
        hpath.nonemptyEndArity lower status edgeForm_eq
      have bottomMem : bottomPort ∈ M.portsOfEdge lower :=
        (M.mem_portsOfEdge lower bottomPort).mpr bottomEdge
      have topMem : topPort ∈ M.portsOfEdge lower :=
        (M.mem_portsOfEdge lower topPort).mpr topEdge
      have ports_eq : bottomPort = topPort :=
        (Finset.card_eq_one_iff_existsUnique.mp edgeCard).unique
          bottomMem topMem
      rw [ports_eq] at bottomSide
      cases bottomSide.symm.trans topSide
  | emptyEnd =>
      exact hpath.not_edgeAtAtomOnSide_of_emptyEnd edgeForm_eq atom .bottom
        serial.1

/-- Every O-atom in well-formed molecule data determines an oriented
Definition 3.10 deletion site.  No splice or target existence is asserted. -/
noncomputable def oDeletionSiteOfOAtom
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (atom : data.incidence.OAtom) : ODeletionSite data.incidence := by
  let M := data.incidence
  let pair := M.bottomPortPair wellFormed.atomsHaveTwoBottomPorts atom.1
  let firstExistence := wellFormed.linePathWellFormed.exists_serialAt_portEdge
    pair.first_mem
  let firstUpper := Classical.choose firstExistence
  have firstSerial := Classical.choose_spec firstExistence
  let secondExistence := wellFormed.linePathWellFormed.exists_serialAt_portEdge
    pair.second_mem
  let secondUpper := Classical.choose secondExistence
  have secondSerial := Classical.choose_spec secondExistence
  let firstStrand : OStrandAt M atom.1 := {
    lower := M.portEdge pair.first
    upper := firstUpper
    serial := firstSerial
  }
  let secondStrand : OStrandAt M atom.1 := {
    lower := M.portEdge pair.second
    upper := secondUpper
    serial := secondSerial
  }
  have firstLower_ne_firstUpper :
      M.portEdge pair.first ≠ firstUpper :=
    serialAt_lower_ne_upper wellFormed.linePathWellFormed
      wellFormed.parentAcyclic firstSerial
  have secondLower_ne_secondUpper :
      M.portEdge pair.second ≠ secondUpper :=
    serialAt_lower_ne_upper wellFormed.linePathWellFormed
      wellFormed.parentAcyclic secondSerial
  have cross_ne {firstEdge secondEdge : M.Edge}
      (firstLine : M.lineOfEdge firstEdge =
        M.lineOfEdge (M.portEdge pair.first))
      (secondLine : M.lineOfEdge secondEdge =
        M.lineOfEdge (M.portEdge pair.second)) :
      firstEdge ≠ secondEdge := by
    intro edges_eq
    exact pair.lineOfPortEdge_ne wellFormed.linePathWellFormed
      (firstLine.symm.trans
        ((congrArg M.lineOfEdge edges_eq).trans secondLine))
  have firstLower_ne_secondLower :
      M.portEdge pair.first ≠ M.portEdge pair.second :=
    cross_ne rfl rfl
  have firstLower_ne_secondUpper :
      M.portEdge pair.first ≠ secondUpper :=
    cross_ne rfl secondSerial.2.2.symm
  have firstUpper_ne_secondLower :
      firstUpper ≠ M.portEdge pair.second :=
    cross_ne firstSerial.2.2.symm rfl
  have firstUpper_ne_secondUpper : firstUpper ≠ secondUpper :=
    cross_ne firstSerial.2.2.symm secondSerial.2.2.symm
  exact {
    atom := atom.1
    isO := atom.2
    first := firstStrand
    second := secondStrand
    bottom_edges := by
      intro edge
      constructor
      · intro incidence
        rcases (M.edgeAtAtomOnSide_iff atom.1 .bottom edge).mp incidence with
          ⟨port, portAtom, portSide, portEdge⟩
        have portMem : port ∈ M.bottomPortsAt atom.1 :=
          (M.mem_bottomPortsAt atom.1 port).mpr ⟨portAtom, portSide⟩
        rcases pair.eq_first_or_eq_second portMem with port_eq | port_eq
        · exact Or.inl (portEdge.symm.trans (congrArg M.portEdge port_eq))
        · exact Or.inr (portEdge.symm.trans (congrArg M.portEdge port_eq))
      · rintro (rfl | rfl)
        · exact firstSerial.1
        · exact secondSerial.1
    top_edges := by
      intro edge
      constructor
      · intro incidence
        rcases wellFormed.linePathWellFormed.exists_serialAt_of_top_incidence
            incidence with ⟨lower, serial⟩
        rcases pair.serialBranch_line_eq_first_or_second serial with
          firstLine | secondLine
        · have edges := M.serialAt_edges_eq_of_same_atom_line
              wellFormed.linePathWellFormed
              firstLine rfl serial firstSerial
          exact Or.inl edges.2
        · have edges := M.serialAt_edges_eq_of_same_atom_line
              wellFormed.linePathWellFormed
              secondLine rfl serial secondSerial
          exact Or.inr edges.2
      · rintro (rfl | rfl)
        · exact firstSerial.2.1
        · exact secondSerial.2.1
    four_edges := by
      simp [firstStrand, secondStrand, firstLower_ne_firstUpper,
        secondLower_ne_secondUpper, firstLower_ne_secondLower,
        firstLower_ne_secondUpper, firstUpper_ne_secondLower,
        firstUpper_ne_secondUpper]
    distinct_lines := pair.lineOfPortEdge_ne wellFormed.linePathWellFormed
  }

private theorem spliceEdgeForms_exists_of_full_serialAt
    {data : MoleculeData} (wellFormed : data.WellFormed)
    (full : data.IsFull) {atom : data.incidence.Atom}
    {lower upper : data.incidence.Edge}
    (serial : data.incidence.SerialAt atom lower upper) :
    ∃ result, OSpliceEdgeForms
      (data.incidence.edgeForm lower) (data.incidence.edgeForm upper) result := by
  have sourceForm (edge : data.incidence.Edge)
      (incidence : data.incidence.EdgeAtAtomOnSide atom .bottom edge ∨
        data.incidence.EdgeAtAtomOnSide atom .top edge) :
      data.incidence.edgeForm edge = .bond ∨
        data.incidence.edgeForm edge = .nonemptyEnd .free := by
    cases edgeForm_eq : data.incidence.edgeForm edge with
    | bond => exact Or.inl rfl
    | nonemptyEnd status =>
        cases status with
        | free => exact Or.inr rfl
        | fixed =>
            exact False.elim
              ((data.incidence.isFull_iff_no_fixedEnd.mp full edge)
                edgeForm_eq)
    | emptyEnd =>
        rcases incidence with incidence | incidence
        · exact False.elim
            (wellFormed.linePathWellFormed
              |>.not_edgeAtAtomOnSide_of_emptyEnd edgeForm_eq atom .bottom
                incidence)
        · exact False.elim
            (wellFormed.linePathWellFormed
              |>.not_edgeAtAtomOnSide_of_emptyEnd edgeForm_eq atom .top
                incidence)
  rcases sourceForm lower (Or.inl serial.1) with lowerBond | lowerFree
  · rcases sourceForm upper (Or.inr serial.2.1) with upperBond | upperFree
    · rw [lowerBond, upperBond]
      exact ⟨.bond, .bondBond⟩
    · rw [lowerBond, upperFree]
      exact ⟨.nonemptyEnd .free, .bondFree⟩
  · rcases sourceForm upper (Or.inr serial.2.1) with upperBond | upperFree
    · rw [lowerFree, upperBond]
      exact ⟨.nonemptyEnd .free, .freeBond⟩
    · rw [lowerFree, upperFree]
      exact ⟨.emptyEnd, .freeFree⟩

/-- On full well-formed data, the automatically selected site has both
Definition 3.10 strand splices supported by the current splice relation. -/
theorem oDeletionSiteOfOAtom_spliceAdmissible_of_full
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (full : data.IsFull) (atom : data.incidence.OAtom) :
    (oDeletionSiteOfOAtom data wellFormed atom).SpliceAdmissible := by
  constructor
  · exact spliceEdgeForms_exists_of_full_serialAt wellFormed full
      (oDeletionSiteOfOAtom data wellFormed atom).first.serial
  · exact spliceEdgeForms_exists_of_full_serialAt wellFormed full
      (oDeletionSiteOfOAtom data wellFormed atom).second.serial

/-- Definition 3.10 O-deletion preserves the absence of fixed ends. -/
theorem ODeletion.target_isFull
    {source target : MoleculeData} (deletion : ODeletion source target)
    (sourceFull : source.IsFull) : target.IsFull := by
  change target.incidence.IsFull
  rw [target.incidence.isFull_iff_no_fixedEnd]
  intro targetEdge targetFixed
  rcases deletion.edgeMap_surjective targetEdge with ⟨sourceEdge, rfl⟩
  by_cases retained : sourceEdge ∉ deletion.site.removedEdges
  · have edgeForm := deletion.survivingEdgeForm_map ⟨sourceEdge, retained⟩
    exact (source.incidence.isFull_iff_no_fixedEnd.mp sourceFull sourceEdge)
      (edgeForm.symm.trans targetFixed)
  · have removed : sourceEdge ∈ deletion.site.removedEdges := by
      simpa only [not_not] using retained
    rw [ODeletionSite.mem_removedEdges_iff] at removed
    rcases removed with rfl | rfl | rfl | rfl
    · rw [deletion.edgeMap_first_lower] at targetFixed
      rcases deletion.firstReplacement_form_cases with h | h | h <;>
        rw [h] at targetFixed <;> cases targetFixed
    · rw [deletion.edgeMap_first_upper] at targetFixed
      rcases deletion.firstReplacement_form_cases with h | h | h <;>
        rw [h] at targetFixed <;> cases targetFixed
    · rw [deletion.edgeMap_second_lower] at targetFixed
      rcases deletion.secondReplacement_form_cases with h | h | h <;>
        rw [h] at targetFixed <;> cases targetFixed
    · rw [deletion.edgeMap_second_upper] at targetFixed
      rcases deletion.secondReplacement_form_cases with h | h | h <;>
        rw [h] at targetFixed <;> cases targetFixed

/-- The site-indexed target-existence criterion implies Definition 3.11
normalization for full well-formed molecules. -/
theorem allODeletedCMolecule_nonempty_of_atSiteExistence_full
    (existence : ODeletionAtSiteExistenceCriterion) :
    ∀ data : MoleculeData, data.WellFormed → data.IsFull →
      Nonempty (AllODeletedCMolecule data) := by
  intro data wellFormed full
  by_cases isC : data.IsCMolecule
  · exact ⟨allODeletedCMoleculeSelf data wellFormed isC⟩
  · have oAtomNonempty : Nonempty data.incidence.OAtom := by
      by_contra noOAtom
      apply isC
      intro atom
      cases atomKind_eq : data.incidence.atomKind atom with
      | C => rfl
      | O => exact False.elim (noOAtom ⟨⟨atom, atomKind_eq⟩⟩)
    let atom := Classical.choice oAtomNonempty
    let site := oDeletionSiteOfOAtom data wellFormed atom
    have admissible : site.SpliceAdmissible :=
      oDeletionSiteOfOAtom_spliceAdmissible_of_full
        data wellFormed full atom
    rcases existence data site wellFormed admissible with ⟨first⟩
    rcases allODeletedCMolecule_nonempty_of_atSiteExistence_full existence
        first.target first.target_wellFormed
        (first.deletion.target_isFull full) with ⟨rest⟩
    exact ⟨⟨rest.target, .step first.deletion rest.deletion⟩⟩
termination_by data => Fintype.card data.incidence.OAtom
decreasing_by
  exact first.deletion.card_targetOAtom_lt_source

end

end Boltzmann.Molecule
