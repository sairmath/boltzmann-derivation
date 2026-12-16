module

public import Boltzmann.Molecule.ODeletionTargetAtomValence
public import Boltzmann.Molecule.ODeletionTargetLinePathWellFormed
public import Boltzmann.Molecule.ODeletionTargetStructuralWellFormed

/-!
# Canonical O-deletion at an admissible site

The exact raw surgery now supplies every field needed for a certified
O-deletion.  Endpoint transport determines the target molecule data, while
line-path contraction, retained-atom valence, parent acyclicity, layer
compatibility, and initial-link compatibility prove that target well formed.

Consequently every splice-admissible O-deletion site of a well-formed source
has a canonical completed deletion.  This discharges the site-indexed
existence criterion without any target-side premise.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletionRawIncidenceAtSiteResult

variable {source : MoleculeData}
  {site : ODeletionSite source.incidence}
  (raw : ODeletionRawIncidenceAtSiteResult source.incidence site)
  (ends : raw.EndTransport)

/-- Exact raw O-deletion and endpoint transport preserve complete molecule
well-formedness. Every target field is derived from the source certificate;
no target-side premise or completed deletion is used. -/
theorem targetWellFormed (sourceWellFormed : source.WellFormed) :
    (oDeletionRawIncidenceTargetData source site raw ends).WellFormed where
  linePathWellFormed :=
    raw.linePathWellFormed sourceWellFormed.linePathWellFormed ends
  atomsHaveTwoTopPorts :=
    raw.atomsHaveTwoTopPorts sourceWellFormed.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts :=
    raw.atomsHaveTwoBottomPorts sourceWellFormed.atomsHaveTwoBottomPorts
  parentAcyclic := raw.parentAcyclic sourceWellFormed
  layerWellFormed := raw.layerWellFormed ends sourceWellFormed
  initialLinkWellFormed := raw.initialLinkWellFormed ends sourceWellFormed

end ODeletionRawIncidenceAtSiteResult

/-- Canonical raw surgery and endpoint transport satisfy the complete
boundary for every admissible site of a well-formed source. -/
noncomputable def canonicalODeletionAtSiteCompletion
    (source : MoleculeData) (site : ODeletionSite source.incidence)
    (sourceWellFormed : source.WellFormed)
    (admissible : site.SpliceAdmissible) :
    ODeletionRawIncidenceAtSiteCompletion source site
      (canonicalODeletionRawIncidenceAtSiteResultOfAdmissible
        site admissible) := by
  let raw := canonicalODeletionRawIncidenceAtSiteResultOfAdmissible
    site admissible
  let ends := canonicalODeletionEndTransportAtSiteOfAdmissible
    source site sourceWellFormed admissible
  refine {
    ends := ends
    targetWellFormed := raw.targetWellFormed ends sourceWellFormed
  }

/-- The canonical completed surgery gives a certified deletion at the
prescribed admissible site. -/
noncomputable def canonicalODeletionAtSiteResult
    (source : MoleculeData) (site : ODeletionSite source.incidence)
    (sourceWellFormed : source.WellFormed)
    (admissible : site.SpliceAdmissible) :
    ODeletionAtSiteResult source site :=
  (canonicalODeletionAtSiteCompletion source site sourceWellFormed admissible)
    |>.toAtSiteResult sourceWellFormed

/-- The canonical construction proves site-indexed existence of O-deletion
at every splice-admissible site of every well-formed source. -/
theorem oDeletionAtSiteExistenceCriterion_proved :
    ODeletionAtSiteExistenceCriterion := by
  intro source site sourceWellFormed admissible
  exact ⟨canonicalODeletionAtSiteResult
    source site sourceWellFormed admissible⟩

end

end Boltzmann.Molecule
