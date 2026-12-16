module

public import Boltzmann.Molecule.Section14RegularTreeClassCancellation
public import Boltzmann.Molecule.Section14TreeClassEmbedding
public import Boltzmann.HardSphere.ExactDefinition320TFinite

/-!
# The full non-descendant regular class sum in Proposition 14.2

The original tree quotient embeds injectively in the original exact T
quotient. Its proved finiteness supplies the actual full finite sum, with
one summand per original class. The intrinsic involution automatically
preserves this full carrier, so no chosen finite-family closure condition
or cancellation identity is left to the caller. The summands are the
constructed signed normalized regular integrals at the fixed root phase.
The separate physical IN identification is not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

/-- The original non-descendant tree quotient is finite by its proved
injective inclusion in the original exact T quotient. -/
theorem section14NonDescendantTreeClass_finite
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ) :
    Finite (Section14NonDescendantTreeClass parameters.ell parameters.clusterCap n) :=
  Finite.of_injective _ (section14TreeClassToExactT_injective parameters n)

/-- Sum the constructed actual regular integrals over every original
non-descendant tree class, with literal multiplicity one. -/
def section14RegularNonDescendantSum (parameters : MoleculeData.Definition320TParameters)
    (n : ℕ) {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (z : PhasePoint d) : ℝ :=
  letI : Finite (Section14NonDescendantTreeClass parameters.ell parameters.clusterCap n) :=
    section14NonDescendantTreeClass_finite parameters n
  letI := Fintype.ofFinite (Section14NonDescendantTreeClass parameters.ell parameters.clusterCap n)
  ∑ moleculeClass : Section14NonDescendantTreeClass parameters.ell parameters.clusterCap n,
    section14RegularTreeClassIntegral moleculeClass epsilon tau g z

/-- The full original non-descendant class sum of the actual regular
integrals vanishes at every root phase. All finite and pairing obligations
are supplied by the original molecule constructions and proved identities. -/
theorem section14RegularNonDescendantSum_eq_zero
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ) {d : ℕ}
    (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) (z : PhasePoint d) :
    section14RegularNonDescendantSum parameters n epsilon tau g z = 0 := by
  letI : Finite (Section14NonDescendantTreeClass parameters.ell parameters.clusterCap n) :=
    section14NonDescendantTreeClass_finite parameters n
  letI := Fintype.ofFinite (Section14NonDescendantTreeClass parameters.ell parameters.clusterCap n)
  exact section14RegularTreeClassIntegral_sum_eq_zero
    (Finset.univ : Finset (Section14NonDescendantTreeClass parameters.ell parameters.clusterCap n))
    (fun _ _ => Finset.mem_univ _) hd positiveEpsilon tau g hg z

end

end Boltzmann.Molecule
