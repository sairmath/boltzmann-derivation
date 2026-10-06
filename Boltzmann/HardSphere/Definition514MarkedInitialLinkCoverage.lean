module

public import Boltzmann.HardSphere.Definition514ComponentInternalLinkFamily

/-!
# Complete link coverage under explicit incident-line marking

Definition 3.1(3), printed p. 26, attaches each initial link to its two
bottom ends. The later construction around (5.87)--(5.88), printed
pp. 57--58, identifies `H0` with the lines involved in the initial links.
This motivates the explicit specialization here: every original line
incident to any original link has its physical label in `Hprev`.

Under that hypothesis both endpoints of every link belong to the canonical
residual. The actual residual/single component link family therefore
recovers the whole original link carrier, using the internal-link subtype
equivalence and its literal inverse-naming decoder. Empty lines, diagonal
links, shared endpoints, and empty link carriers remain included.

The marking hypothesis is not inferred for arbitrary Definition 5.14 or
Section 5 marked objects. No full ambient isomorphism, outer decoder
injectivity, or factorization statement is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (hmarked : ∀ (link : M.1.data.incidence.Link)
      (line : M.1.data.incidence.Line),
      M.1.data.links.LineIncident M.1.wellFormed.lineEndWellFormed link line →
        M.1.labels line ∈ Hprev)

include hmarked in
/-- If all initial-link incident lines are marked, each actual original
link is internal to the canonical residual, including both endpoint slots. -/
theorem definition514InitialLink_internal_canonicalResidual_of_incidentLabels_marked
    (link : M.1.data.incidence.Link) :
    M.1.data.InitialLinkInternalToMoleculeComponents
      (definition514CanonicalResidualComponents M.1 Hprev) link := by
  intro endEdge incident
  let line := M.1.data.incidence.lineOfEdge endEdge.1
  have marked : M.1.labels line ∈ Hprev :=
    hmarked link line
      ((M.1.data.links.lineIncident_iff_exists_end
        M.1.wellFormed.lineEndWellFormed link line).mpr
          ⟨endEdge, incident, rfl⟩)
  change M.1.data.incidence.moleculeComponentOfEdge endEdge.1 ∈
    definition514CanonicalResidualComponents M.1 Hprev
  rw [M.1.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    M.1.wellFormed.linePathWellFormed line endEdge.1 rfl]
  change definition57ExactComponentOfLine M.1 line ∈
    definition514CanonicalResidualComponents M.1 Hprev
  unfold definition514CanonicalResidualComponents
  refine Finset.mem_filter.mpr ⟨?_, Or.inl ?_⟩
  · exact Finset.mem_image.mpr
      ⟨line, M.1.data.incidence.mem_lineFinset line, rfl⟩
  · exact ⟨line, (M.1.labels.mem_linesLabeledBy Hprev line).mpr marked, rfl⟩

/-- The actual component link family recovers every original link under
the explicit incident-line marking hypothesis. No link is added or renamed. -/
def definition514ComponentLinkFamilyEquivOfIncidentLabelsMarked :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Link) ≃
      M.1.data.incidence.Link :=
  (definition514ComponentInternalLinkFamilyEquiv M Hprev).trans
    (Equiv.subtypeUnivEquiv fun link =>
      ⟨none,
        definition514InitialLink_internal_canonicalResidual_of_incidentLabels_marked
          M Hprev hmarked link⟩)

/-- The whole-link equivalence uses the same exact inverse canonical naming
as the internal-link family, without an additional alignment hypothesis. -/
@[simp]
theorem definition514ComponentLinkFamilyEquivOfIncidentLabelsMarked_apply
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Link) :
    definition514ComponentLinkFamilyEquivOfIncidentLabelsMarked
        M Hprev hmarked entry =
      ((definition514ActualComponentRestriction M Hprev entry.1
        ).linkEquiv.symm entry.2).1 :=
  rfl

end

end Boltzmann.HardSphere
