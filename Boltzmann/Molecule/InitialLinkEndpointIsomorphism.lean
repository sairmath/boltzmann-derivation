module

public import Boltzmann.Molecule.Isomorphism

/-!
# Exact initial-link endpoint transport through incidence isomorphisms

Source: the bottom-end/particle-line bijection in Definitions 3.1(2)--(3)
and 3.6(1), printed pages 26--27, of the locked arXiv:2408.07818v3 paper.

The full symmetric-square bijection commutes with an actual incidence
isomorphism. Therefore transport of each literal initial-link bottom-end
pair is equivalent to transport of its full line pair. Diagonal pairs,
shared endpoints, and all raw link identities are retained; no forest,
label, endpoint-ordering, or counting condition is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

theorem RawIncidenceIso.bottomEndPairToLinePair_map
    {source target : RawIncidence} (iso : RawIncidenceIso source target)
    (hsource : source.LineEndWellFormed) (htarget : target.LineEndWellFormed)
    (pair : Sym2 source.BottomEnd) :
    htarget.bottomEndPairEquivLinePair (Sym2.map iso.bottomEndEquiv pair) =
      Sym2.map iso.lineEquiv (hsource.bottomEndPairEquivLinePair pair) := by
  induction pair using Sym2.inductionOn with
  | _ first second =>
      simp only [Sym2.map_mk,
        RawIncidence.LineEndWellFormed.bottomEndPairEquivLinePair_apply_mk,
        RawIncidenceIso.coe_bottomEndEquiv, iso.lineOfEdge_map]

theorem RawIncidenceIso.linkEnds_map_iff_linkLines_map
    {source target : RawIncidence} (iso : RawIncidenceIso source target)
    (sourceLinks : InitialLinkData source) (targetLinks : InitialLinkData target)
    (hsource : source.LineEndWellFormed) (htarget : target.LineEndWellFormed)
    (link : source.Link) :
    targetLinks.linkEnds (iso.linkEquiv link) =
        Sym2.map iso.bottomEndEquiv (sourceLinks.linkEnds link) ↔
      targetLinks.linkLines htarget (iso.linkEquiv link) =
        Sym2.map iso.lineEquiv (sourceLinks.linkLines hsource link) := by
  rw [← htarget.bottomEndPairEquivLinePair.injective.eq_iff]
  change targetLinks.linkLines htarget (iso.linkEquiv link) =
      htarget.bottomEndPairEquivLinePair
        (Sym2.map iso.bottomEndEquiv (sourceLinks.linkEnds link)) ↔ _
  rw [RawIncidenceIso.bottomEndPairToLinePair_map]
  rfl

end

end Boltzmann.Molecule
