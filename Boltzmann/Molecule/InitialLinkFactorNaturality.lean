module

public import Boltzmann.Molecule.AssociatedIntegralNaturality

/-!
# Initial-link factors under exact molecule-data isomorphism

Source: locked arXiv:2408.07818v3, complete printed pages 26--27 and
32--34, especially the unordered initial links in Definition 3.1 and the
literal two-branch factor in equation (3.9).

The target configuration is pulled back through the existing exact finite
coordinate equivalence. Compatible normalized charts identify the physical
particles at each linked bottom end. The unordered link endpoints themselves
are transported by the actual molecule-data isomorphism, not by an assumed
distance or factor equality.

Boundary conventions are retained explicitly and transported through the
link-identity equivalence. Thus equality cases keep the SAME selected printed
branch. Neither positivity nor measurability or integrability is needed for
these finite identities. No prescribed dynamics, integral realization,
quotient descent, or weighted equation (5.88) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

noncomputable section

/-- Every actual unordered initial-link distance is preserved by a complete
molecule-data isomorphism and compatible normalized configuration charts. -/
theorem initialLinkDistance_comp_configurationEquiv
    {d : ℕ} {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (z : Boltzmann.Configuration d target.incidence.lineCount)
    (link : source.incidence.Link) :
    initialLinkDistance sourceWF sourceLabels (iso.configurationEquiv d z) link =
      initialLinkDistance targetWF targetLabels z
        (iso.incidenceIso.linkEquiv link) := by
  obtain ⟨⟨first, second⟩, hends⟩ := Sym2.mk_surjective (source.links.linkEnds link)
  have hsource : source.links.linkEnds link = Sym2.mk first second := hends.symm
  have htarget : target.links.linkEnds (iso.incidenceIso.linkEquiv link) =
      Sym2.mk (iso.incidenceIso.bottomEndEquiv first)
        (iso.incidenceIso.bottomEndEquiv second) := by
    rw [iso.linkEnds_map, hsource]
    rfl
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk sourceWF sourceLabels
    (iso.configurationEquiv d z) link first second hsource,
    initialLinkDistance_eq_of_linkEnds_eq_mk targetWF targetLabels z
      (iso.incidenceIso.linkEquiv link)
      (iso.incidenceIso.bottomEndEquiv first)
      (iso.incidenceIso.bottomEndEquiv second) htarget]
  simp only [RawIncidenceIso.coe_bottomEndEquiv, iso.incidenceIso.lineOfEdge_map,
    iso.configurationEquiv_apply]
  rw [compatible (source.incidence.lineOfEdge first.1),
    compatible (source.incidence.lineOfEdge second.1)]

/-- The complete equation-(3.9) product is preserved, with each explicit
boundary choice transported along the actual link-identity equivalence. -/
theorem initialLinkFactor_comp_configurationEquiv
    {d : ℕ} {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (boundary : source.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d target.incidence.lineCount) :
    initialLinkFactor sourceWF sourceLabels boundary epsilon
        (iso.configurationEquiv d z) =
      initialLinkFactor targetWF targetLabels
        (fun link ↦ boundary (iso.incidenceIso.linkEquiv.symm link)) epsilon z := by
  unfold initialLinkFactor
  apply Finset.prod_equiv iso.incidenceIso.linkEquiv
  · intro link
    simp only [RawIncidence.mem_linkFinset]
  · intro link _
    unfold initialLinkSingleFactor
    rw [iso.initialLinkDistance_comp_configurationEquiv sourceWF targetWF
      sourceLabels targetLabels compatible z link]
    simp only [Equiv.symm_apply_apply]

end

end Boltzmann.Molecule.MoleculeDataIso
