module

public import Boltzmann.HardSphere.Definition514ComponentInternalLinkFamily

/-!
# Exact initial-link endpoint readers for canonical component families

Definition 3.1(3), printed p. 26, records an initial link by its unordered
bottom-end pair. The component decomposition preceding (5.58)--(5.61),
printed pp. 52--53, must preserve that pair whenever the link is retained
by an actual canonical component restriction.

The bottom-end decoder below is the inverse of that genuine restriction's
bottom-end equivalence followed by the original subtype value. Both the
original edge identity and the full unordered link pair are read through
the actual realization fields. Diagonal pairs, shared endpoints, and empty
particle-line ends are preserved. No original link is assumed to lie in
some component slot: the link-family reader uses only the internal-link
subtype, and asserts no ambient isomorphism or outer decoder injectivity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- Decode a canonical component bottom end through its actual restriction
equivalence, retaining the original bottom-end identity and membership. -/
def definition514ComponentBottomEndSource
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.incidence.BottomEnd →
      M.1.data.incidence.BottomEnd :=
  fun endEdge =>
    ((definition514ActualComponentRestriction M Hprev part
      ).bottomEndEquiv.symm endEdge).1

/-- Decoding a bottom end agrees with decoding its literal underlying edge. -/
theorem definition514ComponentBottomEndSource_edge
    (part : Option (Definition514SingleRoot M Hprev))
    (endEdge : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd) :
    (definition514ComponentBottomEndSource M Hprev part endEdge).1 =
      ((definition514ActualComponentRestriction M Hprev part
        ).edgeEquiv.symm endEdge.1).1 := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  have mapped := restriction.bottomEndEquiv_edge
    (restriction.bottomEndEquiv.symm endEdge)
  rw [restriction.bottomEndEquiv.apply_symm_apply] at mapped
  have decoded := congrArg
    (fun edge => (restriction.edgeEquiv.symm edge).1) mapped
  rw [restriction.edgeEquiv.symm_apply_apply] at decoded
  exact decoded.symm

/-- Each decoded original internal link has exactly the unordered pair
obtained by decoding both bottom ends of its actual local link. -/
theorem definition514ComponentInternalLinkFamilyEquiv_linkEnds
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Link) :
    M.1.data.links.linkEnds
        (definition514ComponentInternalLinkFamilyEquiv M Hprev entry).1 =
      Sym2.map (definition514ComponentBottomEndSource M Hprev entry.1)
        ((definition514ComponentPart M Hprev entry.1).data.links.linkEnds entry.2) := by
  rcases entry with ⟨part, link⟩
  let restriction := definition514ActualComponentRestriction M Hprev part
  have mapped := restriction.linkEnds_map (restriction.linkEquiv.symm link)
  rw [restriction.linkEquiv.apply_symm_apply] at mapped
  have decoded := congrArg
    (Sym2.map (fun endEdge => (restriction.bottomEndEquiv.symm endEdge).1)) mapped
  rw [Sym2.map_map] at decoded
  simp only [Function.comp_def, Equiv.symm_apply_apply] at decoded
  rw [ComponentRestrictionLink.linkEnds_map_val] at decoded
  exact decoded.symm

end

end Boltzmann.HardSphere
