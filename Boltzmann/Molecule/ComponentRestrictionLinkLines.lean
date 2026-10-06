module

public import Boltzmann.Molecule.ComponentRestriction
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism

/-!
# Full initial-link line pairs under genuine component restriction

Definition 3.1(2)--(3), printed p. 26, identifies an initial link's unordered
bottom-end pair with its unordered particle-line pair. The restriction to
complete components keeps an original link precisely when both endpoints
are retained; it does not shorten a crossing link.

Here an actual `ComponentRestrictionRealization` decodes the full target
line pair to the original source line pair. Its stored endpoint map and
bottom-end-of-line map derive the commuting square; no independent line
alignment is supplied. A second theorem composes an actual local molecule
data isomorphism with that same restriction. Diagonal pairs, shared
endpoints, and empty-line bottom ends remain in the symmetric square.

Neither theorem asserts that every original link is retained, nor constructs
a restriction realization from a component selection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

noncomputable section

variable {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}

/-- Decoding both target line endpoints through the actual restriction
recovers the exact unordered line pair of the retained original link. -/
theorem linkLines_decode
    (realization : ComponentRestrictionRealization source target components)
    (link : target.incidence.Link) :
    source.links.linkLines realization.sourceWellFormed.lineEndWellFormed
        (realization.linkEquiv.symm link).1 =
      Sym2.map (fun line => (realization.lineEquiv.symm line).1)
        (target.links.linkLines realization.targetWellFormed.lineEndWellFormed link) := by
  let decodeEnd := fun endEdge : target.incidence.BottomEnd =>
    (realization.bottomEndEquiv.symm endEdge).1
  have endpoints : source.links.linkEnds (realization.linkEquiv.symm link).1 =
      Sym2.map decodeEnd (target.links.linkEnds link) := by
    have mapped := realization.linkEnds_map (realization.linkEquiv.symm link)
    rw [realization.linkEquiv.apply_symm_apply] at mapped
    have decoded := congrArg (Sym2.map decodeEnd) mapped
    rw [Sym2.map_map] at decoded
    simp only [Function.comp_def, decodeEnd, Equiv.symm_apply_apply] at decoded
    rw [ComponentRestrictionLink.linkEnds_map_val] at decoded
    exact decoded.symm
  have owners (endEdge : target.incidence.BottomEnd) :
      source.incidence.lineOfEdge (decodeEnd endEdge).1 =
        (realization.lineEquiv.symm (target.incidence.lineOfEdge endEdge.1)).1 := by
    have mapped := realization.bottomEndOf_map
      (realization.lineEquiv.symm (target.incidence.lineOfEdge endEdge.1))
    rw [realization.lineEquiv.apply_symm_apply,
      realization.targetWellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge] at mapped
    have decoded := congrArg
      (fun endEdge => (realization.bottomEndEquiv.symm endEdge).1) mapped
    rw [realization.bottomEndEquiv.symm_apply_apply] at decoded
    have owned := congrArg
      (fun endEdge : source.incidence.BottomEnd =>
        source.incidence.lineOfEdge endEdge.1) decoded
    exact owned.trans
      (realization.sourceWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _)
  change Sym2.map (fun endEdge : source.incidence.BottomEnd =>
      source.incidence.lineOfEdge endEdge.1)
      (source.links.linkEnds (realization.linkEquiv.symm link).1) =
    Sym2.map (fun line => (realization.lineEquiv.symm line).1)
      (Sym2.map (fun endEdge : target.incidence.BottomEnd =>
        target.incidence.lineOfEdge endEdge.1) (target.links.linkEnds link))
  rw [endpoints, Sym2.map_map, Sym2.map_map]
  apply congrArg (fun reader => Sym2.map reader (target.links.linkEnds link))
  funext endEdge
  exact owners endEdge

/-- A genuine local molecule-data isomorphism followed by the actual
restriction decoder transports the complete unordered original link pair.
The well-formedness proofs are those of these same local and target data. -/
theorem linkLines_decode_comp_dataIso
    (realization : ComponentRestrictionRealization source target components)
    {localData : MoleculeData} (iso : MoleculeDataIso localData target)
    (hlocal : localData.WellFormed) (link : localData.incidence.Link) :
    source.links.linkLines realization.sourceWellFormed.lineEndWellFormed
        (realization.linkEquiv.symm (iso.incidenceIso.linkEquiv link)).1 =
      Sym2.map (fun line =>
        (realization.lineEquiv.symm (iso.incidenceIso.lineEquiv line)).1)
        (localData.links.linkLines hlocal.lineEndWellFormed link) := by
  rw [realization.linkLines_decode]
  have mapped := (iso.incidenceIso.linkEnds_map_iff_linkLines_map
    localData.links target.links hlocal.lineEndWellFormed
    realization.targetWellFormed.lineEndWellFormed link).mp (iso.linkEnds_map link)
  rw [mapped, Sym2.map_map]
  rfl

end

end Boltzmann.Molecule.ComponentRestrictionRealization
