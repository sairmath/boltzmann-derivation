module

public import Boltzmann.Estimates.Proposition72LayeredCodeGeometry

/-!
# Existing source callers retain the common code-recovery interface

Both coercions only forget source clauses through the already proved
explicit geometry projections. CoeOut infers the original source parameters
from the supplied source, including Gamma; it never constructs a source
from a weaker geometry. Original namespace recovery calls remain usable.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

/-- Keep original truncation calls while forgetting unused source clauses. -/
instance realScaleTruncationLayeredCodeCoe
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule} :
    CoeOut (RealScaleTruncationFClauses scales Gamma ell M)
      (Proposition72LayeredCodeGeometry ell M) :=
  ⟨RealScaleTruncationFClauses.codeGeometry⟩

/-- The error source supplies the same original geometry, with no top D. -/
instance realScaleErrorLayeredCodeCoe
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule} :
    CoeOut (RealScaleErrorFClauses scales Gamma ell M)
      (Proposition72LayeredCodeGeometry ell M) :=
  ⟨RealScaleErrorFClauses.codeGeometry⟩

end Boltzmann.Molecule.Section10
