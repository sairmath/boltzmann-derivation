module

public import Boltzmann.Molecule.Definition73AssembledRegularCollisionTimes
public import Boltzmann.Molecule.Definition73AssembledPhysicalCollisionCatalogue
public import Boltzmann.Molecule.Definition73AssembledFreeFlightLaw
public import Boltzmann.HardSphere.CertifiedFiniteLocalCandidateUniqueness

/-!
# An exact governing-source criterion for the concrete regular C/O assembly

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7--3.8
and 3.15--3.17, Remark 7.4(1), Proposition 7.5, and Appendix A,
printed pages 4, 27--30, 64--67 and 186--188.

The candidate is the EXISTING complete regular C/O assembled trajectory,
with its actual normalized physical labels and real atom times. Its global
admissibility, actual finite collision history and pointwise free-flight
law are DERIVED from that original geometric state. None is supplied as
a new candidate certificate, regularity or phase-alignment hypothesis.

For an actual finite-history certificate of Pro with the same initial
configuration, original CLOSED-prefix agreement is equivalent to the
following explicit source test strictly BEFORE the query: the ORIGINAL
non-strict precontact together with Pro=true holds exactly for the
literal physical pairs and times in the actual C-atom catalogue.
Disabled, omitted and grazing contacts are not silently removed.

The forward implication uses strict collision locality and the original
certificate's actual collision iff. The reverse constructs the local laws,
uses the candidate's proved pointwise motion, and applies finite local-
candidate uniqueness. No governing oracle is identified with an unrelated
completedBefore gate. This is a concrete candidate source IFF, not its
measurability, a complete word partition, or Proposition 7.5 itself.

Terminal collisions of the ORIGINAL paths are allowed. The source test
excludes the query itself, whose path value is incoming: this theorem does
NOT identify terminal outgoing germs or the original closed event graphs.
Query zero, negative excluded atom times and isolated lines are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- A concrete regular assembled candidate gives an exact source criterion
in original physical C-atom times and pairs. No candidate governing
certificate or selected-oracle alignment is assumed. -/
theorem prefixEquivalent_definition73AssembledTrajectory_iff_governingCollisionCatalogue
    {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (source : ModifiedDynamicsCertificate epsilon Pro initial) (query : ℝ≥0)
    (sourceRegular : RegularTrajectoryOn epsilon source.trajectory query)
    (initialEq : hpath.definition73AssembledTrajectory labels state.1 state.2 0 = initial) :
    let candidate := hpath.definition73AssembledTrajectory labels state.1 state.2
    let admissible := hpath.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective
    TrajectoryPrefixEquivalent query source.trajectory candidate ↔
      ∀ time : ℝ≥0, time < query → ∀ pair : DistinctParticlePair M.lineCount,
        (ParticlePairPrecollisionalAt epsilon candidate time pair ∧
          Pro time (admissibleHistoryOfTrajectory candidate admissible time) pair = true) ↔
        ∃ atom : M.CollisionAtom, state.2 atom.1 = (time : ℝ) ∧
          pair.1 = Sym2.mk
            (labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomFirst)))
            (labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomSecond))) := by
  dsimp only
  let candidate := hpath.definition73AssembledTrajectory labels state.1 state.2
  have admissible : AdmissibleTrajectory epsilon candidate :=
    hpath.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective
  have candidateRegular : RegularTrajectoryOn epsilon candidate query :=
    hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query
  have motion : OriginalFreeFlightTrajectory epsilon candidate :=
    hpath.originalFreeFlightTrajectory_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective
  constructor
  · intro agrees time before pair
    have history : TrajectoryPrefixEquivalent time candidate source.trajectory := by
      apply trajectoryPrefixEquivalent_iff.mpr
      intro earlier earlierBound
      exact ((trajectoryPrefixEquivalent_iff.mp agrees) earlier
        (earlierBound.trans before.le)).symm
    have pairs : ParticlePairCollisionAt epsilon source.trajectory time pair ↔
        ParticlePairCollisionAt epsilon candidate time pair := by
      constructor
      · rintro ⟨first, second, normal, pairEq, collision⟩
        exact ⟨first, second, normal, pairEq,
          (agrees.collisionAtPair_iff_of_lt before epsilon first second normal).mp collision⟩
      · rintro ⟨first, second, normal, pairEq, collision⟩
        exact ⟨first, second, normal, pairEq,
          (agrees.collisionAtPair_iff_of_lt before epsilon first second normal).mpr collision⟩
    exact (modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro
      admissible source.admissible history pair).trans
      ((source.collision_iff_enabled time pair).symm.trans
        (pairs.trans (hpath.particlePairCollisionAt_definition73AssembledTrajectory_iff_exists_collisionAtom
          labels presentations hepsilon state hregular horder hinjective time pair)))
  · intro tested
    have collisions : ∀ time : ℝ≥0, time < query → ∀ pair : DistinctParticlePair M.lineCount,
        ParticlePairCollisionAt epsilon candidate time pair ↔
          ModifiedCollisionEnabledAt Pro candidate candidateRegular.admissible time pair := by
      intro time before pair
      exact (hpath.particlePairCollisionAt_definition73AssembledTrajectory_iff_exists_collisionAtom
        labels presentations hepsilon state hregular horder hinjective time pair).trans
        (tested time before pair).symm
    apply source.prefixEquivalent_of_localGoverningLaws sourceRegular
      candidateRegular initialEq collisions
    intro particle time before notEnabled
    apply motion particle time
    intro originalCollision
    obtain ⟨partner, normal, collision⟩ :=
      (admissible.particleCollisionAt_iff_originalParticleCollisionAt particle time).mpr
        originalCollision
    have actual : ParticlePairCollisionAt epsilon candidate time
        (distinctParticlePair particle partner collision.precollisional.1) :=
      (particlePairCollisionAt_distinctParticlePair_iff collision.precollisional.1).mpr
        ⟨normal, collision⟩
    exact notEnabled ⟨partner, collision.precollisional.1,
      (collisions time before _).mp actual⟩

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
