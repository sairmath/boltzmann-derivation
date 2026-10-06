module

public import Boltzmann.HardSphere.Section14ActualAllOReadback
public import Boltzmann.HardSphere.Section5MarkedActualNativeLocal

/-!
# The actual all-O signed native operator

The genuine geometric raw fiber is free, while the complete original
signed multiplier remains present at the inverse physical input. This
is the all-O operator readback used before its physical marginal is
changed to the original retained contact-kernel coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualAllOOperator

open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualAE.Topological Section14ActualAllOReadback
open scoped NNReal

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (H : Finset ℕ) (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) H)
private abbrev localM (part : Part split small H) :=
  definition514ActualComponentOneLayerMolecule (retained split small) H part

/-- The complete real signed operator, with every original weight,
reads its genuine inverse free input on an output conull set. -/
theorem ae_actualAllO_nativeOperator
    (part : Part split small H)
    (noC : ∀ atom : (localM split small H part).molecule.data.incidence.Atom,
      (localM split small H part).molecule.data.incidence.atomKind atom ≠ .C)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (localM split small H part).molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d (localM split small H part).molecule.data.incidence.lineCount → ℝ,
        markedActualNativeLocalOperator split small H roots hd positive tau part density output =
          markedActualNativeLocalWeight split small H roots hd positive tau part
            (configurationFreeTransport (-(tau.1 : ℝ)) output) *
          density (configurationFreeTransport (-(tau.1 : ℝ)) output) := by
  have raw := ae_actualAllO_phaseFiberSum
    (markedActualDeletion split small H roots part) noC Identity.equivFin hd positive tau tau.1
  filter_upwards [raw] with output same
  intro density
  exact same (fun initial =>
    markedActualNativeLocalWeight split small H roots hd positive tau part initial * density initial)

end
end Boltzmann.HardSphere.Section14ActualAllOOperator
