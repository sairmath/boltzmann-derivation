module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# Uniqueness of genuine complete-component restriction realizations

Source: arXiv:2408.07818v3, the complete-component restrictions in
(5.26)--(5.29). Two supplied realizations of the SAME retained source
components differ only by their finite identity names. The comparison
preserves every primitive incidence map, both end statuses, layer data,
and the exact unordered initial-link pairs. This will compare actual
interaction-boundary component presentations, not merely their cardinalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization
noncomputable section

variable {source firstTarget secondTarget : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

/-- The exact five-carrier renaming between two realizations of the same
source restriction. -/
def section5ComparisonRawIso
    (first : ComponentRestrictionRealization source firstTarget components)
    (second : ComponentRestrictionRealization source secondTarget components) :
    RawIncidenceIso firstTarget.incidence secondTarget.incidence where
  atomEquiv := first.atomEquiv.symm.trans second.atomEquiv
  edgeEquiv := first.edgeEquiv.symm.trans second.edgeEquiv
  portEquiv := first.portEquiv.symm.trans second.portEquiv
  lineEquiv := first.lineEquiv.symm.trans second.lineEquiv
  linkEquiv := first.linkEquiv.symm.trans second.linkEquiv
  atomKind_map atom := by
    obtain ⟨atom, rfl⟩ := first.atomEquiv.surjective atom
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, second.atomKind_map, first.atomKind_map]
  edgeForm_map edge := by
    obtain ⟨edge, rfl⟩ := first.edgeEquiv.surjective edge
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, second.edgeForm_map, first.edgeForm_map]
  portEdge_map port := by
    obtain ⟨port, rfl⟩ := first.portEquiv.surjective port
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, second.portEdge_map, first.portEdge_map]
  portAtom_map port := by
    obtain ⟨port, rfl⟩ := first.portEquiv.surjective port
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, second.portAtom_map, first.portAtom_map]
  portSide_map port := by
    obtain ⟨port, rfl⟩ := first.portEquiv.surjective port
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, second.portSide_map, first.portSide_map]
  lineOfEdge_map edge := by
    obtain ⟨edge, rfl⟩ := first.edgeEquiv.surjective edge
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, second.lineOfEdge_map, first.lineOfEdge_map]

/-- The induced bottom-end map is the actual supplied end comparison, not
a newly chosen endpoint bijection. -/
theorem section5ComparisonRawIso_bottomEnd
    (first : ComponentRestrictionRealization source firstTarget components)
    (second : ComponentRestrictionRealization source secondTarget components)
    (ending : ComponentRestrictionBottomEnd source components) :
    (first.section5ComparisonRawIso second).bottomEndEquiv (first.bottomEndEquiv ending) =
      second.bottomEndEquiv ending := by
  apply Subtype.ext
  simp only [RawIncidenceIso.coe_bottomEndEquiv, section5ComparisonRawIso,
    Equiv.trans_apply, first.bottomEndEquiv_edge, second.bottomEndEquiv_edge,
    Equiv.symm_apply_apply]

/-- Exact molecule-data uniqueness for the genuine restriction carrier. -/
def section5ComparisonDataIso
    (first : ComponentRestrictionRealization source firstTarget components)
    (second : ComponentRestrictionRealization source secondTarget components) :
    MoleculeDataIso firstTarget secondTarget where
  incidenceIso := first.section5ComparisonRawIso second
  bounds_eq := first.bounds_eq.symm.trans second.bounds_eq
  atomLayer_map atom := by
    obtain ⟨atom, rfl⟩ := first.atomEquiv.surjective atom
    change (secondTarget.layers.atomLayer
      (second.atomEquiv (first.atomEquiv.symm (first.atomEquiv atom)))).1 = _
    rw [Equiv.symm_apply_apply, second.atomLayer_map, first.atomLayer_map]
    simp only [AtomLayer.val_cast]
  startLayer_map line := by
    obtain ⟨line, rfl⟩ := first.lineEquiv.surjective line
    change (secondTarget.layers.startLayer
      (second.lineEquiv (first.lineEquiv.symm (first.lineEquiv line)))).1 = _
    rw [Equiv.symm_apply_apply, second.startLayer_map, first.startLayer_map]
    simp only [AtomLayer.val_cast]
  finishLayer_map line := by
    obtain ⟨line, rfl⟩ := first.lineEquiv.surjective line
    change FinishLayer.exactCode (secondTarget.layers.finishLayer
      (second.lineEquiv (first.lineEquiv.symm (first.lineEquiv line)))) = _
    rw [Equiv.symm_apply_apply, second.finishLayer_map, first.finishLayer_map]
    simp only [FinishLayer.exactCode_cast]
  linkEnds_map link := by
    obtain ⟨link, rfl⟩ := first.linkEquiv.surjective link
    change secondTarget.links.linkEnds
      (second.linkEquiv (first.linkEquiv.symm (first.linkEquiv link))) = _
    rw [Equiv.symm_apply_apply, second.linkEnds_map, first.linkEnds_map]
    induction link.linkEnds using Sym2.inductionOn with
    | _ left right =>
        simp only [Sym2.map_mk, first.section5ComparisonRawIso_bottomEnd second]

/-- The exact source edge reader of the comparison. -/
theorem section5ComparisonDataIso_edge
    (first : ComponentRestrictionRealization source firstTarget components)
    (second : ComponentRestrictionRealization source secondTarget components)
    (edge : ComponentRestrictionEdge source components) :
    (first.section5ComparisonDataIso second).incidenceIso.edgeEquiv (first.edgeEquiv edge) =
      second.edgeEquiv edge := congrArg second.edgeEquiv (first.edgeEquiv.symm_apply_apply edge)

/-- The exact source line reader of the comparison. -/
theorem section5ComparisonDataIso_line
    (first : ComponentRestrictionRealization source firstTarget components)
    (second : ComponentRestrictionRealization source secondTarget components)
    (line : ComponentRestrictionLine source first.sourceWellFormed.lineEndWellFormed components) :
    (first.section5ComparisonDataIso second).incidenceIso.lineEquiv (first.lineEquiv line) =
      second.lineEquiv line := congrArg second.lineEquiv (first.lineEquiv.symm_apply_apply line)

end
end Boltzmann.Molecule.ComponentRestrictionRealization
