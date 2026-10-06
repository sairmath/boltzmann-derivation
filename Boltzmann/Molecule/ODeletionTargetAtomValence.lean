module

public import Boltzmann.Molecule.ODeletionRawIncidenceConstruction

/-!
# Atom valence after canonical O-deletion

Deleting an O-atom removes exactly the ports based at that atom.  The port
equivalence in the raw-incidence surgery therefore restricts, on every
retained atom and side, to an equivalence of the corresponding port fibers.
This module uses that restriction to transport the two top-port and two
bottom-port conditions to the deletion target.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletionRawIncidenceAtSiteResult

variable {source : RawIncidence} {site : ODeletionSite source}
  (raw : ODeletionRawIncidenceAtSiteResult source site)

/-- The source and target port fibers agree at a retained atom and fixed
side. -/
private def retainedPortsAtAtomOnSideEquiv
    (atom : RetainedODeletionAtom site) (side : Side) :
    {port // port ∈ source.portsAtAtomOnSide atom.1 side} ≃
      {port // port ∈
        raw.target.portsAtAtomOnSide (raw.atomEquiv atom) side} where
  toFun port := by
    have hsource :=
      (source.mem_portsAtAtomOnSide atom.1 side port.1).mp port.2
    have hretained : source.portAtom port.1 ≠ site.atom := by
      rw [hsource.1]
      exact atom.2
    let retainedPort : RetainedODeletionPort site := ⟨port.1, hretained⟩
    refine ⟨raw.portEquiv retainedPort, ?_⟩
    apply (raw.target.mem_portsAtAtomOnSide (raw.atomEquiv atom) side _).mpr
    constructor
    · rw [raw.portAtom_map]
      exact congrArg raw.atomEquiv (Subtype.ext hsource.1)
    · exact (raw.portSide_map retainedPort).trans hsource.2
  invFun port := by
    let retainedPort : RetainedODeletionPort site := raw.portEquiv.symm port.1
    have hname : raw.portEquiv retainedPort = port.1 :=
      raw.portEquiv.apply_symm_apply port.1
    have htarget :=
      (raw.target.mem_portsAtAtomOnSide (raw.atomEquiv atom) side port.1).mp
        port.2
    refine ⟨retainedPort.1, ?_⟩
    apply (source.mem_portsAtAtomOnSide atom.1 side retainedPort.1).mpr
    constructor
    · have hatom :
          raw.atomEquiv
              ⟨source.portAtom retainedPort.1, retainedPort.2⟩ =
            raw.atomEquiv atom := by
        calc
          raw.atomEquiv
                ⟨source.portAtom retainedPort.1, retainedPort.2⟩ =
              raw.target.portAtom (raw.portEquiv retainedPort) :=
            (raw.portAtom_map retainedPort).symm
          _ = raw.target.portAtom port.1 := by rw [hname]
          _ = raw.atomEquiv atom := htarget.1
      exact congrArg Subtype.val (raw.atomEquiv.injective hatom)
    · calc
        source.portSide retainedPort.1 =
            raw.target.portSide (raw.portEquiv retainedPort) :=
          (raw.portSide_map retainedPort).symm
        _ = raw.target.portSide port.1 := by rw [hname]
        _ = side := htarget.2
  left_inv port := by
    apply Subtype.ext
    change (raw.portEquiv.symm (raw.portEquiv _)).1 = port.1
    rw [Equiv.symm_apply_apply]
  right_inv port := by
    apply Subtype.ext
    exact raw.portEquiv.apply_symm_apply port.1

/-- Exact side-resolved port-cardinality transport at a retained atom. -/
private theorem card_portsAtRetainedAtomOnSide
    (atom : RetainedODeletionAtom site) (side : Side) :
    (raw.target.portsAtAtomOnSide (raw.atomEquiv atom) side).card =
      (source.portsAtAtomOnSide atom.1 side).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (retainedPortsAtAtomOnSideEquiv raw atom side)).symm

/-- O-deletion preserves the two-top-port condition at every retained atom. -/
theorem atomsHaveTwoTopPorts
    (hsource : source.AtomsHaveTwoTopPorts) :
    raw.target.AtomsHaveTwoTopPorts := by
  intro targetAtom
  let atom : RetainedODeletionAtom site := raw.atomEquiv.symm targetAtom
  have hname : raw.atomEquiv atom = targetAtom :=
    raw.atomEquiv.apply_symm_apply targetAtom
  calc
    (raw.target.topPortsAt targetAtom).card =
        (raw.target.portsAtAtomOnSide (raw.atomEquiv atom) .top).card := by
      rw [hname]
      rfl
    _ = (source.portsAtAtomOnSide atom.1 .top).card :=
      card_portsAtRetainedAtomOnSide raw atom .top
    _ = 2 := hsource atom.1

/-- O-deletion preserves the two-bottom-port condition at every retained
atom. -/
theorem atomsHaveTwoBottomPorts
    (hsource : source.AtomsHaveTwoBottomPorts) :
    raw.target.AtomsHaveTwoBottomPorts := by
  intro targetAtom
  let atom : RetainedODeletionAtom site := raw.atomEquiv.symm targetAtom
  have hname : raw.atomEquiv atom = targetAtom :=
    raw.atomEquiv.apply_symm_apply targetAtom
  calc
    (raw.target.bottomPortsAt targetAtom).card =
        (raw.target.portsAtAtomOnSide (raw.atomEquiv atom) .bottom).card := by
      rw [hname]
      rfl
    _ = (source.portsAtAtomOnSide atom.1 .bottom).card :=
      card_portsAtRetainedAtomOnSide raw atom .bottom
    _ = 2 := hsource atom.1

end ODeletionRawIncidenceAtSiteResult

/-- The canonical admissible O-deletion target preserves both atom-valence
conditions. -/
theorem canonicalODeletionRawIncidenceAtSiteResultOfAdmissible_atomValence
    {source : MoleculeData} (hsource : source.WellFormed)
    (site : ODeletionSite source.incidence)
    (admissible : site.SpliceAdmissible) :
    let raw := canonicalODeletionRawIncidenceAtSiteResultOfAdmissible
      site admissible
    raw.target.AtomsHaveTwoTopPorts ∧
      raw.target.AtomsHaveTwoBottomPorts := by
  let raw := canonicalODeletionRawIncidenceAtSiteResultOfAdmissible
    site admissible
  exact ⟨raw.atomsHaveTwoTopPorts hsource.atomsHaveTwoTopPorts,
    raw.atomsHaveTwoBottomPorts hsource.atomsHaveTwoBottomPorts⟩

end

end Boltzmann.Molecule
