module

public import Boltzmann.Estimates.Prop97QualifiedInterface

/-!
# The specific Section 15 artificial-root caps

Keep the original actual scale parameters and layer bounds. At the selected
top layer, the artificial-root consumer uses particle cap 3 Lambda + 2 and
cluster cap 3 Lambda + 1. All other particle and cluster caps are the
original ones; the single global recollision cap is twice the original Gamma.
This definition supplies no artificial source, qualification or producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule

/-- The one named cap record required by the actual Section 15 consumer. -/
def section15Caps (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) : MoleculeData.Definition320Parameters :=
  let original := parameters.fParameters ell
  { original with
    particleCap := fun layer => if layer = ell.val then
      3 * original.clusterCap ell.val + 2 else original.particleCap layer
    clusterCap := fun layer => if layer = ell.val then
      3 * original.clusterCap ell.val + 1 else original.clusterCap layer
    recollisionCap := 2 * parameters.Gamma }

end Boltzmann.HardSphere.Proposition97Qualified
