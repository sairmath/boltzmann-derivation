import Boltzmann.Molecule.ODeletionAutomaticNormalization
import Boltzmann.Molecule.ODeletionAtSiteCanonicalConstruction
import Boltzmann.Molecule.OCreationDeletedClusters

/-!
# O-deletion normalization on the exact splice-admissible domain

This module replaces global fullness by the local condition actually used by
Definition 3.10 surgery: fixed ends are forbidden only on edges incident to
O-atoms. On well-formed data, this is exactly splice admissibility of every
automatically selected O-deletion site.

The local condition is hereditary under certified O-deletion because
surviving edge forms are unchanged and both replacement forms are a bond, a
free end, or an empty end, never a fixed end. Canonical site surgery and
recursion on the strictly decreasing number of O-atoms then produce a complete
all-O deletion. Fullness remains a sufficient, but stronger, hypothesis.
-/

namespace Boltzmann.Molecule

noncomputable section

/-- Fixed ends may occur in the molecule, but not on an edge incident to an
O-atom. -/
def NoFixedEndIncidentToOAtom (data : MoleculeData) : Prop :=
  ∀ (atom : data.incidence.OAtom) (side : Side)
    (edge : data.incidence.Edge),
    data.incidence.EdgeAtAtomOnSide atom.1 side edge →
      data.incidence.edgeForm edge ≠ .nonemptyEnd .fixed

private theorem OSpliceEdgeForms.first_ne_fixed
    {first second result : EdgeForm}
    (splice : OSpliceEdgeForms first second result) :
    first ≠ .nonemptyEnd .fixed := by
  cases splice <;> simp

private theorem OSpliceEdgeForms.second_ne_fixed
    {first second result : EdgeForm}
    (splice : OSpliceEdgeForms first second result) :
    second ≠ .nonemptyEnd .fixed := by
  exact splice.symm.first_ne_fixed

private theorem exists_oSpliceEdgeForms_of_noFixedAtOAtom
    {data : MoleculeData} (wellFormed : data.WellFormed)
    (noFixed : NoFixedEndIncidentToOAtom data)
    (atom : data.incidence.OAtom)
    {lower upper : data.incidence.Edge}
    (serial : data.incidence.SerialAt atom.1 lower upper) :
    ∃ result, OSpliceEdgeForms
      (data.incidence.edgeForm lower)
      (data.incidence.edgeForm upper) result := by
  have eligible (side : Side) (edge : data.incidence.Edge)
      (incidence : data.incidence.EdgeAtAtomOnSide atom.1 side edge) :
      data.incidence.edgeForm edge = .bond ∨
        data.incidence.edgeForm edge = .nonemptyEnd .free := by
    cases edgeFormEq : data.incidence.edgeForm edge with
    | bond => exact Or.inl rfl
    | nonemptyEnd status =>
        cases status with
        | free => exact Or.inr rfl
        | fixed =>
            exact False.elim
              ((noFixed atom side edge incidence) edgeFormEq)
    | emptyEnd =>
        exact False.elim
          (wellFormed.linePathWellFormed
            |>.not_edgeAtAtomOnSide_of_emptyEnd
              edgeFormEq atom.1 side incidence)
  rcases eligible .bottom lower serial.1 with lowerBond | lowerFree
  · rcases eligible .top upper serial.2.1 with upperBond | upperFree
    · rw [lowerBond, upperBond]
      exact ⟨.bond, .bondBond⟩
    · rw [lowerBond, upperFree]
      exact ⟨.nonemptyEnd .free, .bondFree⟩
  · rcases eligible .top upper serial.2.1 with upperBond | upperFree
    · rw [lowerFree, upperBond]
      exact ⟨.nonemptyEnd .free, .freeBond⟩
    · rw [lowerFree, upperFree]
      exact ⟨.emptyEnd, .freeFree⟩

/-- On well-formed data, absence of fixed ends incident to O-atoms is exactly
splice admissibility of every automatically selected O-deletion site. Fixed
ends on purely C portions remain allowed. -/
theorem noFixedEndIncidentToOAtom_iff_automaticSiteSpliceAdmissible
    (data : MoleculeData) (wellFormed : data.WellFormed) :
    NoFixedEndIncidentToOAtom data ↔
      ∀ atom : data.incidence.OAtom,
        (oDeletionSiteOfOAtom data wellFormed atom).SpliceAdmissible := by
  constructor
  · intro noFixed atom
    let site := oDeletionSiteOfOAtom data wellFormed atom
    exact ⟨
      exists_oSpliceEdgeForms_of_noFixedAtOAtom
        wellFormed noFixed atom site.first.serial,
      exists_oSpliceEdgeForms_of_noFixedAtOAtom
        wellFormed noFixed atom site.second.serial⟩
  · intro admissible atom side edge incidence fixedForm
    let site := oDeletionSiteOfOAtom data wellFormed atom
    rcases admissible atom with
      ⟨⟨firstResult, firstSplice⟩,
        ⟨secondResult, secondSplice⟩⟩
    cases side with
    | bottom =>
        rcases (site.bottom_edges edge).mp incidence with
          firstLower | secondLower
        · subst edge
          exact firstSplice.first_ne_fixed fixedForm
        · subst edge
          exact secondSplice.first_ne_fixed fixedForm
    | top =>
        rcases (site.top_edges edge).mp incidence with
          firstUpper | secondUpper
        · subst edge
          exact firstSplice.second_ne_fixed fixedForm
        · subst edge
          exact secondSplice.second_ne_fixed fixedForm

/-- Deleting one O-atom cannot create a fixed end incident to any retained
O-atom when none was present there before. -/
theorem ODeletion.target_noFixedEndIncidentToOAtom
    {source target : MoleculeData} (deletion : ODeletion source target)
    (sourceNoFixed : NoFixedEndIncidentToOAtom source) :
    NoFixedEndIncidentToOAtom target := by
  intro targetAtom side targetEdge targetIncidence targetFixed
  let retainedAtom : RetainedODeletionAtom deletion.site :=
    deletion.atomEquiv.symm targetAtom.1
  have retainedKind :
      source.incidence.atomKind retainedAtom.1 = .O := by
    have kindMap := deletion.atomKind_map retainedAtom
    rw [deletion.atomEquiv.apply_symm_apply targetAtom.1] at kindMap
    exact kindMap.symm.trans targetAtom.2
  let sourceAtom : source.incidence.OAtom :=
    ⟨retainedAtom.1, retainedKind⟩
  rcases deletion.exists_edgeAtAtomOnSide_of_target
      targetAtom.1 side targetEdge targetIncidence with
    ⟨sourceEdge, sourceIncidence, edgeMapEq⟩
  have mappedFixed :
      target.incidence.edgeForm (deletion.edgeMap sourceEdge) =
        .nonemptyEnd .fixed := by
    rw [edgeMapEq]
    exact targetFixed
  by_cases retained : sourceEdge ∉ deletion.site.removedEdges
  · have sourceFixed :
        source.incidence.edgeForm sourceEdge = .nonemptyEnd .fixed :=
      (deletion.survivingEdgeForm_map
        ⟨sourceEdge, retained⟩).symm.trans mappedFixed
    exact sourceNoFixed sourceAtom side sourceEdge sourceIncidence sourceFixed
  · have removed : sourceEdge ∈ deletion.site.removedEdges := by
      simpa only [not_not] using retained
    rw [ODeletionSite.mem_removedEdges_iff] at removed
    rcases removed with rfl | rfl | rfl | rfl
    · rw [deletion.edgeMap_first_lower] at mappedFixed
      rcases deletion.firstReplacement_form_cases with h | h | h <;>
        rw [h] at mappedFixed <;> cases mappedFixed
    · rw [deletion.edgeMap_first_upper] at mappedFixed
      rcases deletion.firstReplacement_form_cases with h | h | h <;>
        rw [h] at mappedFixed <;> cases mappedFixed
    · rw [deletion.edgeMap_second_lower] at mappedFixed
      rcases deletion.secondReplacement_form_cases with h | h | h <;>
        rw [h] at mappedFixed <;> cases mappedFixed
    · rw [deletion.edgeMap_second_upper] at mappedFixed
      rcases deletion.secondReplacement_form_cases with h | h | h <;>
        rw [h] at mappedFixed <;> cases mappedFixed

/-- Exact global-deletion existence on the edge-local admissible domain. No
fullness or separate site-existence premise is required. -/
theorem allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom :
    ∀ (data : MoleculeData), data.WellFormed →
      NoFixedEndIncidentToOAtom data →
      Nonempty (AllODeletedCMolecule data) := by
  intro data wellFormed noFixed
  by_cases isC : data.IsCMolecule
  · exact ⟨allODeletedCMoleculeSelf data wellFormed isC⟩
  · have oAtomNonempty : Nonempty data.incidence.OAtom := by
      by_contra noOAtom
      apply isC
      intro atom
      cases atomKindEq : data.incidence.atomKind atom with
      | C => rfl
      | O => exact False.elim (noOAtom ⟨⟨atom, atomKindEq⟩⟩)
    let atom := Classical.choice oAtomNonempty
    let site := oDeletionSiteOfOAtom data wellFormed atom
    have siteAdmissible : site.SpliceAdmissible :=
      (noFixedEndIncidentToOAtom_iff_automaticSiteSpliceAdmissible
        data wellFormed).mp noFixed atom
    rcases oDeletionAtSiteExistenceCriterion_proved
        data site wellFormed siteAdmissible with ⟨first⟩
    have targetNoFixed : NoFixedEndIncidentToOAtom first.target :=
      first.deletion.target_noFixedEndIncidentToOAtom noFixed
    rcases allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom
        first.target first.target_wellFormed targetNoFixed with ⟨rest⟩
    exact ⟨⟨rest.target, .step first.deletion rest.deletion⟩⟩
termination_by data => Fintype.card data.incidence.OAtom
decreasing_by
  exact first.deletion.card_targetOAtom_lt_source

/-- Fullness excludes fixed ends everywhere, hence in particular at
O-atoms. -/
theorem noFixedEndIncidentToOAtom_of_full
    (data : MoleculeData) (full : data.IsFull) :
    NoFixedEndIncidentToOAtom data := by
  intro _atom _side edge _incidence
  exact data.incidence.isFull_iff_no_fixedEnd.mp full edge

end

end Boltzmann.Molecule
