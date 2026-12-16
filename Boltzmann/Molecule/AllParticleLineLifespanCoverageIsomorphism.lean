module

public import Boltzmann.Molecule.AllParticleLineLifespanCoverage
public import Boltzmann.Molecule.Isomorphism

/-!
# Isomorphism invariance of all-particle-line lifespan coverage

The exact source and target line carriers remain related by
`RawIncidenceIso.lineEquiv`; dependent physical layers are transported only
through the explicit `bounds_eq` casts stored by `MoleculeDataIso`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace MoleculeDataIso

/-- All-particle-line nonempty-lifespan coverage is invariant under an exact
isomorphism of the complete molecule data. -/
theorem allParticleLinesHaveNonemptyLifespan_iff
    {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    target.layers.AllParticleLinesHaveNonemptyLifespan ↔
      source.layers.AllParticleLinesHaveNonemptyLifespan := by
  constructor
  · intro htarget sourceLine
    have hmapped := htarget (iso.incidenceIso.lineEquiv sourceLine)
    rw [iso.finishLayer_exact, iso.startLayer_exact] at hmapped
    exact (FinishLayer.contains_cast iso.bounds_eq
      (source.layers.finishLayer sourceLine)
      (source.layers.startLayer sourceLine)).mp hmapped
  · intro hsource targetLine
    let sourceLine := iso.incidenceIso.lineEquiv.symm targetLine
    have hmapped :
        (target.layers.finishLayer
            (iso.incidenceIso.lineEquiv sourceLine)).Contains
          (target.layers.startLayer
            (iso.incidenceIso.lineEquiv sourceLine)) := by
      rw [iso.finishLayer_exact, iso.startLayer_exact]
      exact (FinishLayer.contains_cast iso.bounds_eq
        (source.layers.finishLayer sourceLine)
        (source.layers.startLayer sourceLine)).mpr (hsource sourceLine)
    simpa [sourceLine] using hmapped

end MoleculeDataIso

end Boltzmann.Molecule
