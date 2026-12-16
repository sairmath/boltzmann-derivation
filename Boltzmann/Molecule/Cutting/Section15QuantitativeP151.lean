module

public import Boltzmann.Molecule.Cutting.Section15FinalNativePartition
public import Boltzmann.HardSphere.Section15QuantitativeBFKWindow

/-!
# The Proposition 15.1 partition without the subsystem BFK premise

Source: Proposition 15.1 and Proposition 15.2 with footnote 17, printed
pages 178--179, and Appendix A, printed pages 186--188.

`section15FinalNativeInputPartition` took `SubintervalSubsystemBFKInput` as
an explicit premise. That premise is now the proved theorem
`subintervalSubsystemBFKInput`, so it is supplied here and removed from the
signature. Every other premise, the integrated input `Q` (arbitrary, hence
also the PLUS `Q` of the approved Chapter 15 cutting), and the conclusion are
unchanged. The fullness, native connectedness, same-E realization, rank
window and large-`Γ` qualifications remain explicit; this is still not the
unrestricted Proposition 15.1 and is not consumed by Proposition 6.3 yet.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule
open RawIncidence
open scoped NNReal
noncomputable section

/-- `section15FinalNativeInputPartition` with its subsystem BFK premise
discharged by the proved `subintervalSubsystemBFKInput`. -/
theorem section15FinalNativeInputPartition_ofProvedBFK
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N} {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon trajectory tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = trajectory)
    (full : view.data.incidence.IsFull)
    (native : Subsingleton view.data.incidence.MoleculeComponent)
    (Q : Definition73RealAssociatedVariables d view.data.incidence → ℝ)
    (measurable : Measurable Q)
    (ordered : ∀ z ∈ Function.support Q, ∀ a b,
      view.data.incidence.Parent a b → z.2 b ≤ z.2 a)
    (Gamma : ℕ)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) < Gamma)
    (rankWindow : (Gamma : ℤ) < view.data.incidence.recollisionNumber
        view.wellFormed.bondOrientation Finset.univ ∧
      view.data.incidence.recollisionNumber view.wellFormed.bondOrientation Finset.univ ≤
        2 * (Gamma : ℤ))
    (Cstar : ℝ) (logLarge : 1 ≤ |Real.log epsilon|) (exponent : 0 ≤ Cstar) :
    Section15NativeInputCutting view.data d epsilon full view.wellFormed.bondOrientation Q Cstar :=
  section15FinalNativeInputPartition view reduction labels certificate sameTrajectory
    subintervalSubsystemBFKInput full native Q measurable ordered Gamma gammaLarge rankWindow
    Cstar logLarge exponent

end
end Boltzmann.HardSphere.Section15
