module

public import Boltzmann.Molecule.Definition73AssembledCompletedBeforeCollisionGate
public import Boltzmann.Molecule.Definition73AssembledPointwiseFreeFlight
public import Boltzmann.Molecule.Definition73AssembledGeneralAdmissibility
public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# Actual assembled motion laws and the strictly completed collision gate

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7--3.8
and 3.15--3.17, printed pages 4, 27--30. The actual complete regular C/O
assembly satisfies the existing OriginalFreeFlightTrajectory predicate.
Its genuine admissibility identifies each particle velocity jump with
an actual collision involving that particle. Absence of an original
collision therefore gives the already proved pointwise derivative law,
including the exact within-half-line interpretation at time zero.

For the original C-only inverse-clock construction, the actual pair
collision equivalence with the EXISTING gate at completedBefore supplies
the corresponding pointwise law whenever that particle has no partner
satisfying pre-collision and that literal gate. The same original molecule,
labels, real time domain and constructed reduction are retained.

Both laws hold at arbitrary nonnegative queries. The general C/O result
has no global nonnegative atom-time or horizon premise. The C-only gate
consumer retains the original whole-domain and explicit time-injectivity
assumptions needed by its actual reduction; it imposes no query window.
No governing property is defined, no history oracle is identified with
completedBefore, and no prescribed-dynamics certificate is manufactured.
This does not assert nonoverlap, an original hard-sphere trajectory,
grazing or tie nullity, or the physical indicator in Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

namespace RawIncidence.LinePathWellFormed

/-- The actual complete regular C/O assembly satisfies the existing
pointwise equation-(1.3) interface at every original noncollision query. -/
theorem originalFreeFlightTrajectory_definition73AssembledTrajectory_of_allRegular
    {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) :
    OriginalFreeFlightTrajectory epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) := by
  let gamma := hpath.definition73AssembledTrajectory labels state.1 state.2
  have admissible : AdmissibleTrajectory epsilon gamma :=
    hpath.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective
  intro particle query noOriginalCollision
  apply hpath.originalFreeFlightAt_definition73AssembledTrajectory_of_not_velocityDiscontinuousAt
    labels presentations hepsilon state hregular horder hinjective particle query
  intro jump
  obtain ⟨first, second, normal, collision⟩ := admissible.collisionLaw ⟨particle, jump⟩
  have participation : ParticleCollisionAt epsilon gamma particle query := by
    rcases (collision.discontinuities.only particle).mp jump with equal | equal
    · subst first
      exact ⟨second, normal, collision⟩
    · subst second
      exact ⟨first, -normal, collision.swap⟩
  exact noOriginalCollision
    ((admissible.particleCollisionAt_iff_originalParticleCollisionAt particle query).mp
      participation)

end RawIncidence.LinePathWellFormed

namespace MoleculeData.WellFormed

/-- The actual C-only construction obeys the literal pointwise free-flight
clause when no partner satisfies pre-collision and the existing molecule
gate at its actual strict-past atom set. No history-oracle equality is used. -/
theorem originalFreeFlightAt_definition73AssembledTrajectory_of_no_completedBeforeGatePartner
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hC : data.incidence.IsCMolecule)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (hinjective : Function.Injective state.2)
    (particle : Fin data.incidence.lineCount) (query : ℝ≥0) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    let gamma := hWF.linePathWellFormed.definition73AssembledTrajectory
      labels shifted.1 shifted.2
    let reduction := hWF.definition73AssembledAssociatedReduction
      hd hlowest labels presentations tau hepsilon state hC hregular hD hinjective
    (¬ ∃ (other : Fin data.incidence.lineCount) (distinct : particle ≠ other),
      ParticlePairPrecollisionalAt epsilon gamma query
          (distinctParticlePair particle other distinct) ∧
        MoleculePrescribedGate data labels (reduction.completedBefore query)
          (distinctParticlePair particle other distinct)) →
      OriginalFreeFlightAt gamma particle query := by
  let hpath := hWF.linePathWellFormed
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  let gamma := hpath.definition73AssembledTrajectory labels shifted.1 shifted.2
  let reduction := hWF.definition73AssembledAssociatedReduction
    hd hlowest labels presentations tau hepsilon state hC hregular hD hinjective
  change (¬ ∃ (other : Fin data.incidence.lineCount) (distinct : particle ≠ other),
      ParticlePairPrecollisionalAt epsilon gamma query
          (distinctParticlePair particle other distinct) ∧
        MoleculePrescribedGate data labels (reduction.completedBefore query)
          (distinctParticlePair particle other distinct)) →
    OriginalFreeFlightAt gamma particle query
  intro noPartner
  have shiftedRegular : ∀ atom,
      shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin shifted).mp
    simpa only [shifted, MeasurableEquiv.apply_symm_apply] using hregular atom
  have shiftedOrder : ∀ parent child, data.incidence.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child parentRelation
    change state.2 child - origin < state.2 parent - origin
    exact sub_lt_sub_right (hD.2 parent child parentRelation) origin
  have shiftedInjective : Function.Injective shifted.2 := by
    intro first second equal
    apply hinjective
    change state.2 first - origin = state.2 second - origin at equal
    linarith
  have motion : OriginalFreeFlightTrajectory epsilon gamma :=
    hpath.originalFreeFlightTrajectory_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon shifted shiftedRegular shiftedOrder shiftedInjective
  have admissible : AdmissibleTrajectory epsilon gamma :=
    hpath.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon shifted shiftedRegular shiftedOrder shiftedInjective
  apply motion particle query
  intro originalCollision
  obtain ⟨other, normal, collision⟩ :=
    (admissible.particleCollisionAt_iff_originalParticleCollisionAt particle query).mpr
      originalCollision
  have pairCollision : ParticlePairCollisionAt epsilon gamma query
      (distinctParticlePair particle other collision.precollisional.1) :=
    (particlePairCollisionAt_distinctParticlePair_iff collision.precollisional.1).mpr
      ⟨normal, collision⟩
  have gate := hWF.particlePairCollisionAt_definition73AssembledTrajectory_iff_completedBeforeGate
    hd hlowest labels presentations tau hepsilon state hC hregular hD hinjective query
    (distinctParticlePair particle other collision.precollisional.1)
  exact noPartner ⟨other, collision.precollisional.1, gate.mp pairCollision⟩

end MoleculeData.WellFormed

end

end Boltzmann.Molecule
