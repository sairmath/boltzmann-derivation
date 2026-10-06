module

public import Boltzmann.Molecule.Cutting.Section15FinalNativeSource
public import Boltzmann.Molecule.Section15PhysicalNoTwoPrescribed

/-!
# Actual prescribed data removes the NoTwo and orientation inputs

Source: arXiv:2408.07818v3, Proposition 10.4(2) and Proposition 15.1.
The SAME prescribed physical reduction proves original NoTwo pointwise,
and its existing well-formed molecule supplies the canonical orientation.
The exact original gamma/rank window then constructs the entire chain and
one native tree with the unchanged Good/Bad margin on the selected cell.

No NoTwo, final case, final cutting tree or count is assumed. Fullness,
native connectedness and physical support-time order remain qualifications:
they do not follow for an arbitrary positive-layer prescribed view. The
internal same-E realization and independent pointwise subsystem BFK input
are unchanged. This is not the unrestricted source proposition or the
exact-root equation (3.20) / Proposition 6.3 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Source-qualified actual gain with NoTwo derived from the original
prescribed trajectory and orientation derived from the given line paths. -/
theorem section15FinalNativeSource_physical_of_gamma
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N} {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon trajectory tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = trajectory)
    (input : SubintervalSubsystemBFKInput)
    (full : view.data.incidence.IsFull)
    (native : Subsingleton view.data.incidence.MoleculeComponent)
    (profile : view.data.incidence.Section15CombinedProfile view.wellFormed.bondOrientation)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d view.data.incidence))
    (contained : support ⊆ view.data.incidence.section15CombinedCell
      view.wellFormed.bondOrientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, view.data.incidence.Parent a b → z.2 b ≤ z.2 a)
    (Gamma : ℕ)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) < Gamma)
    (rankWindow : (Gamma : ℤ) < view.data.incidence.recollisionNumber
        view.wellFormed.bondOrientation Finset.univ ∧
      view.data.incidence.recollisionNumber view.wellFormed.bondOrientation Finset.univ ≤
        2 * (Gamma : ℤ)) :
    Section15NativeCellGain view.data d epsilon support :=
  section15FinalNativeSource_of_gamma view reduction labels certificate sameTrajectory input
    full (reduction.section15PhysicalNoTwo view.isCMolecule) native view.wellFormed.bondOrientation
    profile support contained ordered Gamma gammaLarge rankWindow

end
end Boltzmann.HardSphere.Section15
