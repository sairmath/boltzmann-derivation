module

public import Boltzmann.Molecule.Definition73FreeEndRetagMolecule
public import Boltzmann.Molecule.Governing

/-!
# Transport the actual O-deletion chain through free end retagging

Every supplied deletion step is retained on the same atom, edge, port,
line and link carriers. Its splice cases remain the four original legal
cases. Bottom and top ends are transported by their literal edge maps,
and every actual unordered initial-link endpoint pair commutes. No new
deletion-existence premise or fixed-end splice case is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletionEndDecoration
open Classical
noncomputable section

private def freeForm : EdgeForm → EdgeForm
  | .nonemptyEnd _ => .nonemptyEnd .free
  | form => form

private theorem freeSplice {first second result : EdgeForm}
    (legal : OSpliceEdgeForms first second result) :
    OSpliceEdgeForms (freeForm first) (freeForm second) (freeForm result) := by
  cases legal with
  | bondBond => exact .bondBond
  | bondFree => exact .bondFree
  | freeBond => exact .freeBond
  | freeFree => exact .freeFree

private def freeSite {raw : RawIncidence} (site : ODeletionSite raw) :
    ODeletionSite raw.definition73FreeEndRetag where
  atom := site.atom
  isO := site.isO
  first := ⟨site.first.lower, site.first.upper, site.first.serial⟩
  second := ⟨site.second.lower, site.second.upper, site.second.serial⟩
  bottom_edges := site.bottom_edges
  top_edges := site.top_edges
  four_edges := site.four_edges
  distinct_lines := site.distinct_lines

private def freeTop (raw : RawIncidence) : raw.TopEnd ≃ raw.definition73FreeEndRetag.TopEnd where
  toFun edge := ⟨edge.1, (raw.definition73FreeEndRetag_isEndOnSide_iff .top edge.1).mpr edge.2⟩
  invFun edge := ⟨edge.1, (raw.definition73FreeEndRetag_isEndOnSide_iff .top edge.1).mp edge.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The SAME one-step surgery after freeing source and target ends, with
its original site and all original carrier maps. The legal splice forms
are transported, not extended to permit fixed-end deletion. -/
def freeStep {source target : MoleculeData} (deletion : ODeletion source target) :
    ODeletion source.definition73FreeEndRetag target.definition73FreeEndRetag where
  sourceWellFormed := deletion.sourceWellFormed.definition73FreeEndRetag
  targetWellFormed := deletion.targetWellFormed.definition73FreeEndRetag
  site := freeSite deletion.site
  firstReplacement := deletion.firstReplacement
  secondReplacement := deletion.secondReplacement
  replacements_ne := deletion.replacements_ne
  edgeMap := deletion.edgeMap
  edgeMap_first_lower := deletion.edgeMap_first_lower
  edgeMap_first_upper := deletion.edgeMap_first_upper
  edgeMap_second_lower := deletion.edgeMap_second_lower
  edgeMap_second_upper := deletion.edgeMap_second_upper
  edgeMap_surjective := deletion.edgeMap_surjective
  edgeMap_eq_iff := deletion.edgeMap_eq_iff
  atomEquiv := deletion.atomEquiv
  survivingEdgeEquiv := deletion.survivingEdgeEquiv
  survivingEdgeEquiv_coe := deletion.survivingEdgeEquiv_coe
  portEquiv := deletion.portEquiv
  lineEquiv := deletion.lineEquiv
  linkEquiv := deletion.linkEquiv
  atomKind_map := deletion.atomKind_map
  survivingEdgeForm_map edge := congrArg freeForm (deletion.survivingEdgeForm_map edge)
  firstReplacementForm := freeSplice deletion.firstReplacementForm
  secondReplacementForm := freeSplice deletion.secondReplacementForm
  portAtom_map := deletion.portAtom_map
  portSide_map := deletion.portSide_map
  portEdge_map := deletion.portEdge_map
  lineOfEdge_map := deletion.lineOfEdge_map
  bounds_eq := deletion.bounds_eq
  atomLayer_map := deletion.atomLayer_map
  startLayer_map := deletion.startLayer_map
  finishLayer_map := deletion.finishLayer_map
  bottomEndEquiv := source.incidence.definition73FreeEndRetagBottomEndEquiv.symm |>.trans
    (deletion.bottomEndEquiv.trans target.incidence.definition73FreeEndRetagBottomEndEquiv)
  bottomEndEquiv_edge edge := deletion.bottomEndEquiv_edge
    (source.incidence.definition73FreeEndRetagBottomEndEquiv.symm edge)
  topEndEquiv := (freeTop source.incidence).symm |>.trans
    (deletion.topEndEquiv.trans (freeTop target.incidence))
  topEndEquiv_edge edge := deletion.topEndEquiv_edge ((freeTop source.incidence).symm edge)
  linkEnds_map link := by
    change Sym2.map target.incidence.definition73FreeEndRetagBottomEndEquiv
        (target.links.linkEnds (deletion.linkEquiv link)) =
      Sym2.map _ (Sym2.map source.incidence.definition73FreeEndRetagBottomEndEquiv
        (source.links.linkEnds link))
    rw [deletion.linkEnds_map]
    induction source.links.linkEnds link using Sym2.inductionOn
    rfl
  sameMaximalOvSegment_iff := deletion.sameMaximalOvSegment_iff

/-- Literal physical line map of the transported one-step deletion. -/
theorem freeStep_lineEquiv {source target : MoleculeData} (deletion : ODeletion source target) :
    (freeStep deletion).lineEquiv = deletion.lineEquiv := rfl

/-- Transport EVERY step of the supplied complete chain. The target is the
free retag of that chain's own actual terminal C-molecule. -/
def freeChain {source target : MoleculeData} (deletion : AllODeletion source target) :
    AllODeletion source.definition73FreeEndRetag target.definition73FreeEndRetag := by
  induction deletion with
  | done data wf isC => exact .done data.definition73FreeEndRetag wf.definition73FreeEndRetag isC
  | step first _ rest => exact .step (freeStep first) rest

/-- Every original particle keeps its exact terminal line through the
entire transported chain, including the zero-step case. -/
theorem freeChain_lineEquiv {source target : MoleculeData} (deletion : AllODeletion source target) :
    (freeChain deletion).lineEquiv = deletion.lineEquiv := by
  induction deletion with
  | done => rfl
  | step first rest ih =>
      change first.lineEquiv.trans (freeChain rest).lineEquiv = first.lineEquiv.trans rest.lineEquiv
      rw [ih]
      rfl

/-- The actual all-O-deleted result for the freely retagged original data. -/
def freeDeleted {source : MoleculeData} (deleted : AllODeletedCMolecule source) :
    AllODeletedCMolecule source.definition73FreeEndRetag where
  target := deleted.target.definition73FreeEndRetag
  deletion := freeChain deleted.deletion

end
end Boltzmann.Molecule.AllODeletionEndDecoration
