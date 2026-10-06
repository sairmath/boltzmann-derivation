module

public import Boltzmann.HardSphere.Definition514AssociatedAtomCarrierGluing

/-!
# Exact internal-link family of the original Definition 5.14 components

Definition 3.1(3), printed p. 26, stores initial links as unordered pairs of
bottom ends. Proposition 5.16, printed pp. 51--53, partitions a molecule into
its residual part and the components indexed by single roots before
(5.58)--(5.61). The actual canonical restrictions retain a source link only
when both of its endpoints belong to the selected component set.

Here the dependent family of those actual restricted link carriers is
identified with precisely the original links internal to some canonical
part. A genuine endpoint and uniqueness of its complete-component owner
prove that an internal link has only one such part. Diagonal links, shared
endpoints, empty particle lines, and an empty residual slot are retained.

No claim is made that every original link is internal to a part. Cross-slot
links are outside this subtype; they are neither deleted from the original
carrier nor assigned to one endpoint's part. This is not an ambient molecule
isomorphism, outer decoder injectivity, or an operator factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private theorem internalLink_part_unique
    {first second : Option (Definition514SingleRoot M Hprev)}
    {link : M.1.data.incidence.Link}
    (hfirst : M.1.data.InitialLinkInternalToMoleculeComponents
      (definition514ActualComponentSet M Hprev first) link)
    (hsecond : M.1.data.InitialLinkInternalToMoleculeComponents
      (definition514ActualComponentSet M Hprev second) link) :
    first = second := by
  obtain ⟨⟨endEdge, otherEnd⟩, hends⟩ :=
    Sym2.mk_surjective (M.1.data.links.linkEnds link)
  have incident : M.1.data.links.EndIncident link endEdge := by
    simp [InitialLinkData.EndIncident, hends.symm]
  exact definition514ActualComponentSet_owner_unique M Hprev
    (hfirst endEdge incident) (hsecond endEdge incident)

/-- The actual canonical component links correspond exactly to the original
links whose complete endpoint pair is internal to some canonical part. -/
def definition514ComponentInternalLinkFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Link) ≃
      {link : M.1.data.incidence.Link //
        ∃ part : Option (Definition514SingleRoot M Hprev),
          M.1.data.InitialLinkInternalToMoleculeComponents
            (definition514ActualComponentSet M Hprev part) link} :=
  Equiv.ofBijective
    (fun entry =>
      ⟨((definition514ActualComponentRestriction M Hprev entry.1
        ).linkEquiv.symm entry.2).1,
        ⟨entry.1, (definition514ActualComponentRestriction M Hprev entry.1
          ).targetLink_isInternal entry.2⟩⟩)
    ⟨by
      rintro ⟨first, firstLink⟩ ⟨second, secondLink⟩ equal
      have sourceEqual :
          ((definition514ActualComponentRestriction M Hprev first
            ).linkEquiv.symm firstLink).1 =
          ((definition514ActualComponentRestriction M Hprev second
            ).linkEquiv.symm secondLink).1 :=
        congrArg Subtype.val equal
      have partEqual : first = second :=
        internalLink_part_unique M Hprev
          ((definition514ActualComponentRestriction M Hprev first
            ).targetLink_isInternal firstLink)
          (sourceEqual.symm ▸
            (definition514ActualComponentRestriction M Hprev second
              ).targetLink_isInternal secondLink)
      subst second
      have linkEqual : firstLink = secondLink :=
        (definition514ActualComponentRestriction M Hprev first
          ).linkEquiv.symm.injective (Subtype.ext sourceEqual)
      subst secondLink
      rfl,
    by
      rintro ⟨link, ⟨part, internal⟩⟩
      let restriction := definition514ActualComponentRestriction M Hprev part
      let retained : ComponentRestrictionLink M.1.data
          (definition514ActualComponentSet M Hprev part) :=
        ⟨link, (M.1.data.mem_initialLinksInternalToMoleculeComponents_iff
          (definition514ActualComponentSet M Hprev part) link).mpr internal⟩
      refine ⟨⟨part, restriction.linkEquiv retained⟩, ?_⟩
      apply Subtype.ext
      change (restriction.linkEquiv.symm (restriction.linkEquiv retained)).1 = link
      exact congrArg Subtype.val (restriction.linkEquiv.symm_apply_apply retained)⟩

/-- The family equivalence decodes each actual local link by the original
canonical restriction's inverse naming, without changing its identity. -/
@[simp]
theorem definition514ComponentInternalLinkFamilyEquiv_apply
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Link) :
    (definition514ComponentInternalLinkFamilyEquiv M Hprev entry).1 =
      ((definition514ActualComponentRestriction M Hprev entry.1
        ).linkEquiv.symm entry.2).1 :=
  rfl

end

end Boltzmann.HardSphere
