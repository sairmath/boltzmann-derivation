module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailFibers
public import Boltzmann.HardSphere.Remark513Equation532UpperDefinition511

/-!
# Bounded fixed-count fibers for the equation-(5.32) upper class sum

Definition 5.7 bounds the particle number of the molecule classes used in
Proposition 5.12.  Once that uniform bound and finiteness of every intrinsic
particle-count fiber have been proved, the complete Definition-5.11 error
quotient is finite.  This module isolates that purely combinatorial reduction
and its immediate equation-(5.32) summability consequence.

Neither combinatorial input is inhabited here.  In particular, the current
library still lacks a finite enumeration of normalized Definition-5.11 error
classes at fixed particle count and the aggregate particle-count bound derived
from the component and cluster bounds in Definition 5.7.

No field of `Definition48CorrelationAnalyticBoundary` is used.  Its
`error_series_summable` field controls the different signed grand-canonical
tail series from Definition 4.8.  A reindexing by particle count alone cannot
turn that signed series into the unsigned class sum in equation (5.32).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- A uniform intrinsic particle-count bound and finite fixed-count fibers
make the complete Definition-5.11 error quotient finite.

The fiber finiteness premise is retained at every count up to the bound
instead of being hidden in a global quotient instance.  The uniform bound
embeds the quotient into the finite sigma type of the fibers whose counts
lie in `Fin (particleCountBound + 1)`. -/
theorem definition511FError_finite_of_bounded_particleCount_fibers
    {parameters : Definition57Parameters} {ell s : ℕ}
    (particleCountBound : ℕ)
    (particleCount_le : ∀ moleculeClass :
      Definition511FError parameters ell s,
      definition537Definition511FErrorParticleCount moleculeClass ≤
        particleCountBound)
    (fiberFinite : ∀ (p : ℕ), p ≤ particleCountBound → Finite
      {moleculeClass : Definition511FError parameters ell s //
        definition537Definition511FErrorParticleCount moleculeClass = p}) :
    Finite (Definition511FError parameters ell s) := by
  let boundedFiber :=
    Σ p : Fin (particleCountBound + 1),
      {moleculeClass : Definition511FError parameters ell s //
        definition537Definition511FErrorParticleCount moleculeClass = p.1}
  letI (p : Fin (particleCountBound + 1)) : Finite
      {moleculeClass : Definition511FError parameters ell s //
        definition537Definition511FErrorParticleCount moleculeClass = p.1} :=
    fiberFinite p.1 (Nat.le_of_lt_succ p.isLt)
  letI : Finite boundedFiber := inferInstance
  let encode : Definition511FError parameters ell s → boundedFiber :=
    fun moleculeClass ↦
      ⟨⟨definition537Definition511FErrorParticleCount moleculeClass,
          Nat.lt_succ_of_le (particleCount_le moleculeClass)⟩,
        ⟨moleculeClass, rfl⟩⟩
  exact Finite.of_injective encode (by
    intro first second equal
    exact congrArg (fun indexed : boundedFiber ↦ indexed.2.1) equal)

/-- The same two combinatorial inputs supply the pointwise outer
equation-(5.32) upper summability domain.

No positivity assumption on `epsilon` is needed for this finite-index
argument, and no `tsum` of a potentially nonsummable fiber is inspected. -/
theorem
    definition511FErrorEquation532UpperSummable_of_bounded_particleCount_fibers
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s)
    (particleCountBound : ℕ)
    (particleCount_le : ∀ moleculeClass :
      Definition511FError parameters ell s,
      definition537Definition511FErrorParticleCount moleculeClass ≤
        particleCountBound)
    (fiberFinite : ∀ (p : ℕ), p ≤ particleCountBound → Finite
      {moleculeClass : Definition511FError parameters ell s //
        definition537Definition511FErrorParticleCount moleculeClass = p}) :
    Definition511FErrorEquation532UpperSummable parameters s realizations
      naturality density densityInvariant integrableFamily z := by
  letI : Finite (Definition511FError parameters ell s) :=
    definition511FError_finite_of_bounded_particleCount_fibers
      particleCountBound particleCount_le fiberFinite
  exact Definition511FErrorEquation532UpperSummable.of_finite parameters s
    realizations naturality density densityInvariant integrableFamily z

end

end Boltzmann.HardSphere
