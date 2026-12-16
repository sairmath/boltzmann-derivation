module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop97InitialGainLeafLedger

/-!
# Reuse the proved once-gain ledger on the qualified leaf

The existing ledger is independent of the input factor: it follows from
the literal prefix gain bijection and the legal cuts. Instantiate its
unused input argument with the actual physical fields and a certified
original boundary factor. That auxiliary factor is never identified with
the qualified relaxed Q, and neither Q nor its support enters this proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule

noncomputable section

/-- Qualified legal leaves retain the original already-proved once-gain ledger. -/
theorem gainPaidOnce_of_legal
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (legal : leaf.2.Legal (initialState (word.target leaf.1))) :
    GainPaidOnce (epsilon := epsilon) word leaf := by
  let physical : Proposition97Blueprint.SourceInput source d epsilon :=
    { dimension := input.dimension
      full := input.full
      lowest := input.lowest
      labels := input.labels
      tau := input.tau
      fA := input.fA
      initialLinks := AdmissibleInitialLinkFactor.ofBoundary
        source.molecule.wellFormed input.labels epsilon (fun _ => .near)
      presentations := input.presentations }
  exact Proposition97Blueprint.gainPaidOnce_of_legal physical word leaf legal

end
end Boltzmann.HardSphere.Proposition97Qualified
