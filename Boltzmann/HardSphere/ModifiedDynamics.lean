module

public import Boltzmann.Basic.Measure
public import Boltzmann.HardSphere.FreeFlight
public import Boltzmann.HardSphere.OriginalFlow

/-!
# Modified hard-sphere dynamics

This file formalizes paper Definition 3.15 and the interfaces discussed in
Remark 3.16.  A governing property is a deterministic Boolean function of an
admissible history prefix and an unordered pair of distinct labels.  A
modified-dynamics certificate packages a candidate trajectory, its initial
value, the exact collision gate, and the pointwise equation (1.3) whenever a
particle has no enabled collision partner.

The initial configuration is an element of the full ambient configuration
space.  In particular, no `Nonoverlap` hypothesis is imposed, so configurations
with `dist x_i x_j < epsilon` are allowed exactly as stated in Remark 3.16.

Definition 3.15 and Remark 3.16 do not by themselves prove existence or
uniqueness for every governing property.  Accordingly, this file defines
certificate and almost-everywhere well-definedness predicates, but proves no
general existence theorem.  A total realization used to define the flow map is
explicitly supplied as data.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Filter
open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-! ## Histories and prefix locality -/

/-- The closed time prefix `[0,t]` used in Definition 3.15(2b). -/
abbrev HistoryTime (t : ℝ≥0) := Set.Icc (0 : ℝ≥0) t

/-- A trajectory history whose domain is exactly the closed prefix `[0,t]`.
It contains no values after `t`. -/
abbrev TrajectoryHistory (d N : ℕ) (t : ℝ≥0) :=
  HistoryTime t → Boltzmann.Configuration d N

/-- Restrict a full nonnegative-time trajectory to the exact prefix `[0,t]`. -/
def restrictTrajectory {d N : ℕ} (gamma : RawTrajectory d N) (t : ℝ≥0) :
    TrajectoryHistory d N t :=
  fun s => gamma s.1

@[simp]
theorem restrictTrajectory_apply {d N : ℕ} (gamma : RawTrajectory d N)
    (t : ℝ≥0) (s : HistoryTime t) :
    restrictTrajectory gamma t s = gamma s.1 :=
  rfl

/-- Two full trajectories represent the same history at time `t` precisely
when they agree at every time in `[0,t]`. -/
def TrajectoryPrefixEquivalent {d N : ℕ} (t : ℝ≥0)
    (gamma delta : RawTrajectory d N) : Prop :=
  restrictTrajectory gamma t = restrictTrajectory delta t

@[refl]
theorem TrajectoryPrefixEquivalent.refl {d N : ℕ} (t : ℝ≥0)
    (gamma : RawTrajectory d N) :
    TrajectoryPrefixEquivalent t gamma gamma :=
  rfl

@[symm]
theorem TrajectoryPrefixEquivalent.symm {d N : ℕ} {t : ℝ≥0}
    {gamma delta : RawTrajectory d N}
    (h : TrajectoryPrefixEquivalent t gamma delta) :
    TrajectoryPrefixEquivalent t delta gamma :=
  Eq.symm h

@[trans]
theorem TrajectoryPrefixEquivalent.trans {d N : ℕ} {t : ℝ≥0}
    {gamma delta eta : RawTrajectory d N}
    (hgd : TrajectoryPrefixEquivalent t gamma delta)
    (hde : TrajectoryPrefixEquivalent t delta eta) :
    TrajectoryPrefixEquivalent t gamma eta :=
  Eq.trans hgd hde

/-- Quantified form of exact prefix equivalence. -/
theorem trajectoryPrefixEquivalent_iff {d N : ℕ} {t : ℝ≥0}
    {gamma delta : RawTrajectory d N} :
    TrajectoryPrefixEquivalent t gamma delta ↔
      ∀ s : ℝ≥0, s ≤ t → gamma s = delta s := by
  constructor
  · intro h s hs
    exact congrFun h ⟨s, bot_le, hs⟩
  · intro h
    funext s
    exact h s.1 s.2.2

/-- A finite history is admissible when it is the prefix of an admissible
trajectory in the sense of Definition 3.7.  The witness is existential and
therefore is not available to a governing property: the property receives
only the restricted history itself. -/
def HistoryIsAdmissible {d N : ℕ} (epsilon : ℝ) (t : ℝ≥0)
    (history : TrajectoryHistory d N t) : Prop :=
  ∃ gamma : RawTrajectory d N,
    AdmissibleTrajectory epsilon gamma ∧ restrictTrajectory gamma t = history

/-- Exact characterization of the extension-based history predicate in terms
of prefix equivalence. -/
theorem historyIsAdmissible_restrictTrajectory_iff
    {d N : ℕ} {epsilon : ℝ} {t : ℝ≥0} (gamma : RawTrajectory d N) :
    HistoryIsAdmissible epsilon t (restrictTrajectory gamma t) ↔
      ∃ delta : RawTrajectory d N,
        AdmissibleTrajectory epsilon delta ∧
          TrajectoryPrefixEquivalent t delta gamma := by
  rfl

/-- Every prefix actually used by a globally admissible certified trajectory
is admitted by `HistoryIsAdmissible`; no additional extendability assumption
is imposed on such a prefix. -/
theorem historyIsAdmissible_restrictTrajectory {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} (admissible : AdmissibleTrajectory epsilon gamma)
    (t : ℝ≥0) :
    HistoryIsAdmissible epsilon t (restrictTrajectory gamma t) :=
  ⟨gamma, admissible, rfl⟩

/-- An admissible history prefix.  Its data component has domain `[0,t]`, so a
governing property cannot inspect the future of a realizing trajectory. -/
abbrev AdmissibleHistory (d N : ℕ) (epsilon : ℝ) (t : ℝ≥0) :=
  {history : TrajectoryHistory d N t // HistoryIsAdmissible epsilon t history}

/-- The admissible history induced by an admissible full trajectory. -/
def admissibleHistoryOfTrajectory {d N : ℕ} {epsilon : ℝ}
    (gamma : RawTrajectory d N) (admissible : AdmissibleTrajectory epsilon gamma)
    (t : ℝ≥0) : AdmissibleHistory d N epsilon t :=
  ⟨restrictTrajectory gamma t, historyIsAdmissible_restrictTrajectory admissible t⟩

@[simp]
theorem admissibleHistoryOfTrajectory_apply {d N : ℕ} {epsilon : ℝ}
    (gamma : RawTrajectory d N) (admissible : AdmissibleTrajectory epsilon gamma)
    (t : ℝ≥0) (s : HistoryTime t) :
    (admissibleHistoryOfTrajectory gamma admissible t).1 s = gamma s.1 :=
  rfl

/-- Admissible histories are extensionally equal when all their values on the
closed prefix agree. -/
@[ext]
theorem AdmissibleHistory.ext {d N : ℕ} {epsilon : ℝ} {t : ℝ≥0}
    {first second : AdmissibleHistory d N epsilon t}
    (h : ∀ s, first.1 s = second.1 s) : first = second := by
  apply Subtype.ext
  funext s
  exact h s

/-- Prefix-equivalent admissible trajectories induce literally equal
admissible-history arguments.  This is the key future-independence bridge. -/
theorem admissibleHistoryOfTrajectory_eq_of_prefixEquivalent
    {d N : ℕ} {epsilon : ℝ} {t : ℝ≥0}
    {gamma delta : RawTrajectory d N}
    (hgamma : AdmissibleTrajectory epsilon gamma)
    (hdelta : AdmissibleTrajectory epsilon delta)
    (hprefix : TrajectoryPrefixEquivalent t gamma delta) :
    admissibleHistoryOfTrajectory gamma hgamma t =
      admissibleHistoryOfTrajectory delta hdelta t := by
  apply Subtype.ext
  funext s
  exact congrFun hprefix s

/-! ## Unordered distinct particle pairs and governing properties -/

/-- An unordered pair of labels with the diagonal removed. -/
def DistinctLabelPair (Label : Type*) :=
  {pair : Sym2 Label // ¬ pair.IsDiag}

/-- The unordered pair of distinct labels used by the `Fin N` formulation in
Definition 3.15(1). -/
abbrev DistinctParticlePair (N : ℕ) := DistinctLabelPair (Fin N)

/-- Construct an unordered distinct particle pair from an ordered pair and a
proof that its entries differ. -/
def distinctParticlePair {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    DistinctParticlePair N :=
  ⟨Sym2.mk i j, by simpa using hij⟩

@[simp]
theorem distinctParticlePair_val {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    (distinctParticlePair i j hij).1 = Sym2.mk i j :=
  rfl

/-- The unordered pair constructor is independent of the chosen ordering. -/
theorem distinctParticlePair_swap {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    distinctParticlePair i j hij = distinctParticlePair j i hij.symm := by
  apply Subtype.ext
  exact Sym2.eq_swap

/-- Extensionality of unordered distinct pairs by their underlying labels. -/
@[ext]
theorem DistinctLabelPair.ext {Label : Type*}
    {first second : DistinctLabelPair Label} (h : first.1 = second.1) :
    first = second :=
  Subtype.ext h

/-- Paper Definition 3.15(1): a governing property has a uniquely determined
Boolean truth value for every admissible history and every unordered pair of
distinct particles. -/
abbrev ModifiedGoverningProperty (d N : ℕ) (epsilon : ℝ) :=
  (t : ℝ≥0) → AdmissibleHistory d N epsilon t → DistinctParticlePair N → Bool

/-- Extensionality for governing properties. -/
theorem ModifiedGoverningProperty.ext {d N : ℕ} {epsilon : ℝ}
    {Pro Que : ModifiedGoverningProperty d N epsilon}
    (h : ∀ t history pair, Pro t history pair = Que t history pair) :
    Pro = Que := by
  funext t history pair
  exact h t history pair

/-- A Boolean governing property always has exactly one truth value. -/
theorem governingProperty_existsUnique_truthValue {d N : ℕ} {epsilon : ℝ}
    (Pro : ModifiedGoverningProperty d N epsilon) (t : ℝ≥0)
    (history : AdmissibleHistory d N epsilon t)
    (pair : DistinctParticlePair N) :
    ∃! answer : Bool, Pro t history pair = answer :=
  ⟨Pro t history pair, rfl, fun _answer h => h.symm⟩

/-- Swapping the names of the two particles does not change `Pro`.  This is
not an added symmetry assumption: both displays denote the same unordered pair,
matching the source's phrase “two particles” and the symmetric collision
interaction. -/
theorem governingProperty_distinctParticlePair_swap
    {d N : ℕ} {epsilon : ℝ}
    (Pro : ModifiedGoverningProperty d N epsilon) (t : ℝ≥0)
    (history : AdmissibleHistory d N epsilon t)
    (i j : Fin N) (hij : i ≠ j) :
    Pro t history (distinctParticlePair i j hij) =
      Pro t history (distinctParticlePair j i hij.symm) := by
  rw [distinctParticlePair_swap]

/-- A governing property receives equal arguments from any two admissible
future extensions of the same history prefix. -/
theorem governingProperty_eq_of_prefixEquivalent {d N : ℕ} {epsilon : ℝ}
    (Pro : ModifiedGoverningProperty d N epsilon) {t : ℝ≥0}
    {gamma delta : RawTrajectory d N}
    (hgamma : AdmissibleTrajectory epsilon gamma)
    (hdelta : AdmissibleTrajectory epsilon delta)
    (hprefix : TrajectoryPrefixEquivalent t gamma delta)
    (pair : DistinctParticlePair N) :
    Pro t (admissibleHistoryOfTrajectory gamma hgamma t) pair =
      Pro t (admissibleHistoryOfTrajectory delta hdelta t) pair := by
  rw [admissibleHistoryOfTrajectory_eq_of_prefixEquivalent hgamma hdelta hprefix]

/-! ## Pair-level pre-collisions and collisions -/

/-- The unordered pair is pre-collisional at `t` when one (equivalently,
either) orientation admits a normal satisfying Definition 3.7(2).  The
non-strict sign `collisionCoefficient ... <= 0` is inherited literally from
`PrecollisionalAt`. -/
def ParticlePairPrecollisionalAt {d N : ℕ} (epsilon : ℝ)
    (gamma : RawTrajectory d N) (t : ℝ≥0)
    (pair : DistinctParticlePair N) : Prop :=
  ∃ (i j : Fin N) (omega : Boltzmann.Velocity d),
    pair.1 = Sym2.mk i j ∧ PrecollisionalAt epsilon gamma t i j omega

/-- The unordered pair has a collision in the exact sense of Definition 3.7. -/
def ParticlePairCollisionAt {d N : ℕ} (epsilon : ℝ)
    (gamma : RawTrajectory d N) (t : ℝ≥0)
    (pair : DistinctParticlePair N) : Prop :=
  ∃ (i j : Fin N) (omega : Boltzmann.Velocity d),
    pair.1 = Sym2.mk i j ∧ CollisionAtPair epsilon gamma t i j omega

/-- Strict pre-collision of an unordered pair.  This auxiliary predicate is
used only to expose the measure-zero grazing boundary hidden by the paper's
non-strict `<= 0` convention. -/
def ParticlePairStrictlyPrecollisionalAt {d N : ℕ} (epsilon : ℝ)
    (gamma : RawTrajectory d N) (t : ℝ≥0)
    (pair : DistinctParticlePair N) : Prop :=
  ∃ (i j : Fin N) (omega : Boltzmann.Velocity d),
    pair.1 = Sym2.mk i j ∧
      PrecollisionalAt epsilon gamma t i j omega ∧
      collisionCoefficient (Boltzmann.velocity (gamma t i))
        (Boltzmann.velocity (gamma t j)) omega < 0

/-- A pair is purely grazing when it is pre-collisional but every
pre-collisional normal has zero collision coefficient. -/
def ParticlePairPurelyGrazingAt {d N : ℕ} (epsilon : ℝ)
    (gamma : RawTrajectory d N) (t : ℝ≥0)
    (pair : DistinctParticlePair N) : Prop :=
  ParticlePairPrecollisionalAt epsilon gamma t pair ∧
    ∀ (i j : Fin N) (omega : Boltzmann.Velocity d),
      pair.1 = Sym2.mk i j → PrecollisionalAt epsilon gamma t i j omega →
        collisionCoefficient (Boltzmann.velocity (gamma t i))
          (Boltzmann.velocity (gamma t j)) omega = 0

/-- At positive diameter, the oriented contact normal for a fixed ordered
pair is unique. -/
theorem contactAtNormal_normal_unique {d : ℕ} {epsilon : ℝ}
    (hepsilon : epsilon ≠ 0) {x x1 : Boltzmann.Position d}
    {omega nu : Boltzmann.Velocity d}
    (homega : ContactAtNormal epsilon x x1 omega)
    (hnu : ContactAtNormal epsilon x x1 nu) : omega = nu := by
  have hscaled : epsilon • omega = epsilon • nu :=
    homega.1.symm.trans hnu.1
  calc
    omega = epsilon⁻¹ • (epsilon • omega) :=
      (inv_smul_smul₀ hepsilon omega).symm
    _ = epsilon⁻¹ • (epsilon • nu) := congrArg (epsilon⁻¹ • ·) hscaled
    _ = nu := inv_smul_smul₀ hepsilon nu

/-- For a displayed pair `(i,j)`, unordered pre-collision is equivalent to
the existence of an oriented pre-collision witness for `(i,j)`. -/
theorem particlePairPrecollisionalAt_distinctParticlePair_iff
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {t : ℝ≥0}
    {i j : Fin N} (hij : i ≠ j) :
    ParticlePairPrecollisionalAt epsilon gamma t
        (distinctParticlePair i j hij) ↔
      ∃ omega : Boltzmann.Velocity d,
        PrecollisionalAt epsilon gamma t i j omega := by
  constructor
  · rintro ⟨k, l, omega, hpair, hpre⟩
    change Sym2.mk i j = Sym2.mk k l at hpair
    rcases Sym2.eq_iff.mp hpair with hsame | hswap
    · rcases hsame with ⟨rfl, rfl⟩
      exact ⟨omega, hpre⟩
    · rcases hswap with ⟨rfl, rfl⟩
      exact ⟨-omega, precollisionalAt_swap_neg hpre⟩
  · rintro ⟨omega, hpre⟩
    exact ⟨i, j, omega, rfl, hpre⟩

/-- For a displayed pair `(i,j)`, unordered collision is equivalent to the
existence of a Definition 3.7 collision witness for `(i,j)`. -/
theorem particlePairCollisionAt_distinctParticlePair_iff
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {t : ℝ≥0}
    {i j : Fin N} (hij : i ≠ j) :
    ParticlePairCollisionAt epsilon gamma t
        (distinctParticlePair i j hij) ↔
      ∃ omega : Boltzmann.Velocity d,
        CollisionAtPair epsilon gamma t i j omega := by
  constructor
  · rintro ⟨k, l, omega, hpair, hcollision⟩
    change Sym2.mk i j = Sym2.mk k l at hpair
    rcases Sym2.eq_iff.mp hpair with hsame | hswap
    · rcases hsame with ⟨rfl, rfl⟩
      exact ⟨omega, hcollision⟩
    · rcases hswap with ⟨rfl, rfl⟩
      exact ⟨-omega, hcollision.swap⟩
  · rintro ⟨omega, hcollision⟩
    exact ⟨i, j, omega, rfl, hcollision⟩

/-- Every unordered-pair collision supplies the pre-collisional condition. -/
theorem ParticlePairCollisionAt.precollisional {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {t : ℝ≥0}
    {pair : DistinctParticlePair N}
    (h : ParticlePairCollisionAt epsilon gamma t pair) :
    ParticlePairPrecollisionalAt epsilon gamma t pair := by
  rcases h with ⟨i, j, omega, hpair, hcollision⟩
  exact ⟨i, j, omega, hpair, hcollision.precollisional⟩

/-- The outgoing right limit of the first velocity in a Definition 3.7
collision is its equation-(1.2) post-collisional velocity. -/
theorem CollisionAtPair.hasOutgoingVelocity_first {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {t : ℝ≥0}
    {i j : Fin N} {omega : Boltzmann.Velocity d}
    (h : CollisionAtPair epsilon gamma t i j omega) :
    HasOutgoingVelocityAt gamma i t
      (postVelocity (Boltzmann.velocity (gamma t i))
        (Boltzmann.velocity (gamma t j)) omega) := by
  have hproject :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp h.outgoing
  unfold HasOutgoingVelocityAt trajectoryVelocity
  simpa [Boltzmann.velocity, Function.comp_def, phaseCollisionMap,
    postVelocity] using hproject

/-- A Definition 3.7 collision on an admissible trajectory cannot have zero
collision coefficient: equation (1.2) would then be the identity, and the
incoming left continuity and outgoing right limit would make the velocity
continuous. -/
theorem collisionCoefficient_ne_zero_of_collisionAtPair
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {t : ℝ≥0} {i j : Fin N} {omega : Boltzmann.Velocity d}
    (collision : CollisionAtPair epsilon gamma t i j omega) :
    collisionCoefficient (Boltzmann.velocity (gamma t i))
      (Boltzmann.velocity (gamma t j)) omega ≠ 0 := by
  intro hzero
  have hright : ContinuousWithinAt (trajectoryVelocity gamma i) (Set.Ioi t) t := by
    have hout := collision.hasOutgoingVelocity_first
    change Tendsto (trajectoryVelocity gamma i) (nhdsWithin t (Set.Ioi t))
      (nhds (trajectoryVelocity gamma i t))
    simpa [HasOutgoingVelocityAt, postVelocity, hzero, trajectoryVelocity]
      using hout
  have hcontinuous : VelocityContinuousAt gamma i t := by
    exact continuousAt_iff_continuous_left_right.2
      ⟨admissible.velocityLeftContinuous i t,
        continuousWithinAt_Ioi_iff_Ici.1 hright⟩
  exact collision.discontinuities.first hcontinuous

/-- Thus the paper's non-strict pre-collisional sign is automatically strict
at every realized Definition 3.7 collision. -/
theorem collisionCoefficient_lt_zero_of_collisionAtPair
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {t : ℝ≥0} {i j : Fin N} {omega : Boltzmann.Velocity d}
    (collision : CollisionAtPair epsilon gamma t i j omega) :
    collisionCoefficient (Boltzmann.velocity (gamma t i))
      (Boltzmann.velocity (gamma t j)) omega < 0 :=
  lt_of_le_of_ne collision.precollisional.2.2
    (collisionCoefficient_ne_zero_of_collisionAtPair admissible collision)

/-- Every realized unordered-pair collision is strictly pre-collisional. -/
theorem ParticlePairCollisionAt.strictlyPrecollisional
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {t : ℝ≥0} {pair : DistinctParticlePair N}
    (collision : ParticlePairCollisionAt epsilon gamma t pair) :
    ParticlePairStrictlyPrecollisionalAt epsilon gamma t pair := by
  rcases collision with ⟨i, j, omega, hpair, hcollision⟩
  exact ⟨i, j, omega, hpair, hcollision.precollisional,
    collisionCoefficient_lt_zero_of_collisionAtPair admissible hcollision⟩

/-- On an admissible trajectory, Definition 3.7 collision participation and
Definition 1.1 collision participation are equivalent.  The forward direction
forgets the pre-collisional sign and the exactly-two clause.  Conversely, an
`OriginalParticleCollisionAt` supplies a velocity discontinuity, and the
admissible collision law identifies the unique Definition 3.7 pair containing
that particle. -/
theorem AdmissibleTrajectory.particleCollisionAt_iff_originalParticleCollisionAt
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (i : Fin N) (t : ℝ≥0) :
    ParticleCollisionAt epsilon gamma i t ↔
      OriginalParticleCollisionAt epsilon gamma i t := by
  constructor
  · rintro ⟨j, omega, collision⟩
    exact ⟨j, omega, {
      distinct := collision.precollisional.1
      contact := collision.precollisional.2.1
      firstDiscontinuous := collision.discontinuities.first
      secondDiscontinuous := collision.discontinuities.second
      outgoing := collision.outgoing }⟩
  · rintro ⟨j, omega, originalCollision⟩
    obtain ⟨k, l, nu, collision⟩ :=
      admissible.collisionLaw ⟨i, originalCollision.firstDiscontinuous⟩
    rcases (collision.discontinuities.only i).mp
        originalCollision.firstDiscontinuous with hi | hi
    · subst k
      exact ⟨l, nu, collision⟩
    · subst l
      exact ⟨k, -nu, collision.swap⟩

/-- The pointwise equation (1.3) is independent of whether it is used in the
original or modified dynamics.  This source-facing alias keeps the modified
certificate terminology while reusing the exact within-derivative primitive. -/
abbrev ModifiedFreeFlightAt {d N : ℕ} (gamma : RawTrajectory d N)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  OriginalFreeFlightAt gamma i t

/-! ## Definition 3.15 certificates -/

/-- The collision condition in Definition 3.15(2b): the selected pair is
pre-collisional at `t` and `Pro` is true on the history restricted to `[0,t]`.
-/
def ModifiedCollisionEnabledAt {d N : ℕ} {epsilon : ℝ}
    (Pro : ModifiedGoverningProperty d N epsilon)
    (gamma : RawTrajectory d N)
    (admissible : AdmissibleTrajectory epsilon gamma)
    (t : ℝ≥0) (pair : DistinctParticlePair N) : Prop :=
  ParticlePairPrecollisionalAt epsilon gamma t pair ∧
    Pro t (admissibleHistoryOfTrajectory gamma admissible t) pair = true

/-- Particle `i` satisfies Definition 3.15(2b) with at least one other
particle at time `t`. -/
def ModifiedParticleEnabledAt {d N : ℕ} {epsilon : ℝ}
    (Pro : ModifiedGoverningProperty d N epsilon)
    (gamma : RawTrajectory d N)
    (admissible : AdmissibleTrajectory epsilon gamma)
    (i : Fin N) (t : ℝ≥0) : Prop :=
  ∃ (j : Fin N) (hij : i ≠ j),
    ModifiedCollisionEnabledAt Pro gamma admissible t
      (distinctParticlePair i j hij)

/-- The collision gate reads no outgoing germ or other future data: two
admissible trajectories that agree on `[0,t]` give the same gate at `t`. -/
theorem modifiedCollisionEnabledAt_iff_of_prefixEquivalent
    {d N : ℕ} {epsilon : ℝ}
    (Pro : ModifiedGoverningProperty d N epsilon) {t : ℝ≥0}
    {gamma delta : RawTrajectory d N}
    (hgamma : AdmissibleTrajectory epsilon gamma)
    (hdelta : AdmissibleTrajectory epsilon delta)
    (hprefix : TrajectoryPrefixEquivalent t gamma delta)
    (pair : DistinctParticlePair N) :
    ModifiedCollisionEnabledAt Pro gamma hgamma t pair ↔
      ModifiedCollisionEnabledAt Pro delta hdelta t pair := by
  have ht : gamma t = delta t :=
    (trajectoryPrefixEquivalent_iff.mp hprefix) t le_rfl
  have hPro := governingProperty_eq_of_prefixEquivalent
    Pro hgamma hdelta hprefix pair
  constructor
  · rintro ⟨hpre, htrue⟩
    refine ⟨?_, ?_⟩
    · rcases hpre with ⟨i, j, omega, hpair, hpre⟩
      have hi := congrFun ht i
      have hj := congrFun ht j
      exact ⟨i, j, omega, hpair, by
        simpa only [PrecollisionalAt, hi, hj] using hpre⟩
    · rwa [← hPro]
  · rintro ⟨hpre, htrue⟩
    refine ⟨?_, ?_⟩
    · rcases hpre with ⟨i, j, omega, hpair, hpre⟩
      have hi := congrFun ht i
      have hj := congrFun ht j
      exact ⟨i, j, omega, hpair, by
        simpa only [PrecollisionalAt, hi, hj] using hpre⟩
    · rwa [hPro]

/-- A source-facing certificate for the modified trajectory starting from an
arbitrary ambient initial configuration `z0`.

* `initial` is Definition 3.15(2a).
* `collision_iff_enabled` is the exact iff formulation highlighted in Remark
  3.16: collision iff pre-collisional and `Pro` holds on the known history.
* `freeFlight` is the literal pointwise within-derivative equation (1.3) at
  every time when the particle has no partner satisfying clause (2b).

No non-overlap assumption occurs in this structure. -/
structure ModifiedDynamicsCertificate {d N : ℕ} (epsilon : ℝ)
    (Pro : ModifiedGoverningProperty d N epsilon)
    (z0 : Boltzmann.Configuration d N) where
  dimension_at_least_two : 2 ≤ d
  diameter_positive : 0 < epsilon
  trajectory : RawTrajectory d N
  admissible : AdmissibleTrajectory epsilon trajectory
  initial : trajectory 0 = z0
  collision_iff_enabled : ∀ (t : ℝ≥0) (pair : DistinctParticlePair N),
    ParticlePairCollisionAt epsilon trajectory t pair ↔
      ModifiedCollisionEnabledAt Pro trajectory admissible t pair
  freeFlight : ∀ (i : Fin N) (t : ℝ≥0),
    ¬ ModifiedParticleEnabledAt Pro trajectory admissible i t →
      ModifiedFreeFlightAt trajectory i t

/-- The exact admissible prefix supplied to `Pro` by a certified trajectory. -/
def ModifiedDynamicsCertificate.history {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0) (t : ℝ≥0) :
    AdmissibleHistory d N epsilon t :=
  admissibleHistoryOfTrajectory certificate.trajectory certificate.admissible t

@[simp]
theorem ModifiedDynamicsCertificate.history_val {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0) (t : ℝ≥0) :
    (certificate.history t).1 = restrictTrajectory certificate.trajectory t :=
  rfl

/-- The exact prefix carried by every certificate satisfies the history
admissibility interface, witnessed by the certified full trajectory itself. -/
theorem ModifiedDynamicsCertificate.history_isAdmissible
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0) (t : ℝ≥0) :
    HistoryIsAdmissible epsilon t (restrictTrajectory certificate.trajectory t) :=
  historyIsAdmissible_restrictTrajectory certificate.admissible t

@[simp]
theorem ModifiedDynamicsCertificate.history_apply {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    (t : ℝ≥0) (s : HistoryTime t) :
    (certificate.history t).1 s = certificate.trajectory s.1 :=
  rfl

/-- Restatement of the governing collision iff using the public `history`
projection. -/
theorem ModifiedDynamicsCertificate.pairCollision_iff {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    (t : ℝ≥0) (pair : DistinctParticlePair N) :
    ParticlePairCollisionAt epsilon certificate.trajectory t pair ↔
      ParticlePairPrecollisionalAt epsilon certificate.trajectory t pair ∧
        Pro t (certificate.history t) pair = true :=
  certificate.collision_iff_enabled t pair

/-- Ordered-label form of the exact collision gate.  Both normals remain
existentially quantified, while `Pro` sees only the associated unordered
distinct pair. -/
theorem ModifiedDynamicsCertificate.exists_collisionAtPair_iff
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    (t : ℝ≥0) {i j : Fin N} (hij : i ≠ j) :
    (∃ omega : Boltzmann.Velocity d,
      CollisionAtPair epsilon certificate.trajectory t i j omega) ↔
      (∃ omega : Boltzmann.Velocity d,
        PrecollisionalAt epsilon certificate.trajectory t i j omega) ∧
      Pro t (certificate.history t) (distinctParticlePair i j hij) = true := by
  rw [← particlePairCollisionAt_distinctParticlePair_iff hij,
    certificate.pairCollision_iff,
    particlePairPrecollisionalAt_distinctParticlePair_iff hij]

/-- For positive diameter, any particular oriented pre-collision enabled by
`Pro` is strict.  Hence the equality case in the paper's `<= 0` gate is not
silently changed to `< 0`; rather, it is excluded from realized collisions by
Definition 3.7's velocity-discontinuity requirement. -/
theorem ModifiedDynamicsCertificate.enabled_collisionCoefficient_lt_zero
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    (t : ℝ≥0) {i j : Fin N}
    {omega : Boltzmann.Velocity d}
    (hpre : PrecollisionalAt epsilon certificate.trajectory t i j omega)
    (hPro : Pro t (certificate.history t)
      (distinctParticlePair i j hpre.1) = true) :
    collisionCoefficient (Boltzmann.velocity (certificate.trajectory t i))
      (Boltzmann.velocity (certificate.trajectory t j)) omega < 0 := by
  obtain ⟨nu, hcollision⟩ :=
    (certificate.exists_collisionAtPair_iff t hpre.1).2 ⟨⟨omega, hpre⟩, hPro⟩
  have hnormal : omega = nu :=
    contactAtNormal_normal_unique certificate.diameter_positive.ne'
    hpre.2.1 hcollision.precollisional.2.1
  rw [hnormal]
  exact collisionCoefficient_lt_zero_of_collisionAtPair
    certificate.admissible hcollision

/-- A certified modified collision can occur only under the paper's
pre-collisional condition. -/
theorem ModifiedDynamicsCertificate.pairCollision_requires_precollisional
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    {t : ℝ≥0} {pair : DistinctParticlePair N}
    (hcollision : ParticlePairCollisionAt epsilon certificate.trajectory t pair) :
    ParticlePairPrecollisionalAt epsilon certificate.trajectory t pair :=
  (certificate.pairCollision_iff t pair).mp hcollision |>.1

/-- Any enabled gate in a realized certificate is strictly pre-collisional,
even though the source gate itself correctly retains the non-strict `<= 0`
condition. -/
theorem ModifiedDynamicsCertificate.enabled_strictlyPrecollisional
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    {t : ℝ≥0} {pair : DistinctParticlePair N}
    (henabled : ModifiedCollisionEnabledAt Pro certificate.trajectory
      certificate.admissible t pair) :
    ParticlePairStrictlyPrecollisionalAt epsilon certificate.trajectory t pair :=
  ((certificate.collision_iff_enabled t pair).mpr henabled).strictlyPrecollisional
    certificate.admissible

/-- Consequently, a purely grazing identity update cannot be enabled in a
realized certificate.  Definitions 3.7 and 3.15 use a non-strict sign, so
governing properties that enable such measure-zero states need not admit a
certificate; no general existence theorem is asserted here. -/
theorem ModifiedDynamicsCertificate.not_enabled_of_purelyGrazing
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    {t : ℝ≥0} {pair : DistinctParticlePair N}
    (hgrazing : ParticlePairPurelyGrazingAt epsilon certificate.trajectory t pair) :
    ¬ ModifiedCollisionEnabledAt Pro certificate.trajectory
      certificate.admissible t pair := by
  intro henabled
  rcases certificate.enabled_strictlyPrecollisional henabled with
    ⟨i, j, omega, hpair, hpre, hstrict⟩
  exact (ne_of_lt hstrict) (hgrazing.2 i j omega hpair hpre)

/-- When the governing property is false, a pre-collisional pair does not
collide. -/
theorem ModifiedDynamicsCertificate.not_pairCollision_of_property_false
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    {t : ℝ≥0} {pair : DistinctParticlePair N}
    (hfalse : Pro t (certificate.history t) pair = false) :
    ¬ ParticlePairCollisionAt epsilon certificate.trajectory t pair := by
  intro hcollision
  have htrue := ((certificate.pairCollision_iff t pair).mp hcollision).2
  rw [hfalse] at htrue
  contradiction

/-- Clause (2b) is satisfied by particle `i` exactly when that particle takes
part in a Definition 3.7 collision. -/
theorem ModifiedDynamicsCertificate.modifiedParticleEnabledAt_iff
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    (i : Fin N) (t : ℝ≥0) :
    ModifiedParticleEnabledAt Pro certificate.trajectory
        certificate.admissible i t ↔
      ParticleCollisionAt epsilon certificate.trajectory i t := by
  constructor
  · rintro ⟨j, hij, henabled⟩
    have hpairCollision : ParticlePairCollisionAt epsilon certificate.trajectory t
        (distinctParticlePair i j hij) :=
      (certificate.collision_iff_enabled t (distinctParticlePair i j hij)).mpr henabled
    rcases (particlePairCollisionAt_distinctParticlePair_iff hij).mp hpairCollision with
      ⟨omega, hcollision⟩
    exact ⟨j, omega, hcollision⟩
  · rintro ⟨j, omega, hcollision⟩
    let pair : DistinctParticlePair N :=
      distinctParticlePair i j hcollision.precollisional.1
    have hpairCollision : ParticlePairCollisionAt epsilon certificate.trajectory t pair :=
      (particlePairCollisionAt_distinctParticlePair_iff
        hcollision.precollisional.1).mpr ⟨omega, hcollision⟩
    exact ⟨j, hcollision.precollisional.1,
      (certificate.collision_iff_enabled t pair).mp hpairCollision⟩

/-- The times at which particle `i` satisfies the collision gate with some
other particle. -/
def ModifiedParticleEnabledTimes {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    (i : Fin N) : Set ℝ≥0 :=
  {t | ModifiedParticleEnabledAt Pro certificate.trajectory
    certificate.admissible i t}

/-- Clause (2b) is satisfied by particle `i` at exactly its Definition 3.7
collision times. -/
theorem ModifiedDynamicsCertificate.modifiedParticleEnabledTimes_eq
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    (i : Fin N) :
    ModifiedParticleEnabledTimes certificate i =
      particleCollisionTimes epsilon certificate.trajectory i := by
  ext t
  exact certificate.modifiedParticleEnabledAt_iff i t

/-- The literal pointwise modified free-flight clause implies the pointwise
equation-(1.3) interface used for original dynamics.  Admissibility identifies
the two collision-participation predicates; no extra equivalence is assumed in
the certificate. -/
theorem ModifiedDynamicsCertificate.originalFreeFlightTrajectory
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0) :
    OriginalFreeFlightTrajectory epsilon certificate.trajectory := by
  intro i t hNoOriginalCollision
  apply certificate.freeFlight i t
  intro hEnabled
  have hParticleCollision :
      ParticleCollisionAt epsilon certificate.trajectory i t :=
    (certificate.modifiedParticleEnabledAt_iff i t).mp hEnabled
  exact hNoOriginalCollision
    ((certificate.admissible.particleCollisionAt_iff_originalParticleCollisionAt
      i t).mp hParticleCollision)

/-- The source's pointwise equation (1.3) integrates to the exact affine
free-flight formula on every particle-local Definition 3.7 collision-free open
interval.  This is a derived result rather than the certificate's primitive
clause. -/
theorem ModifiedDynamicsCertificate.freeFlightTrajectory
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0) :
    FreeFlightTrajectory epsilon certificate.trajectory := by
  intro i a b hCollisionFree
  apply certificate.originalFreeFlightTrajectory.intervalFreeFlight i
  refine ⟨hCollisionFree.1, ?_⟩
  rw [Set.disjoint_left]
  intro t ht hOriginalCollision
  exact (Set.disjoint_left.mp hCollisionFree.2 ht)
    ((certificate.admissible.particleCollisionAt_iff_originalParticleCollisionAt
      i t).mpr hOriginalCollision)

/-- Definition 3.15(2c) written directly with the gate from (2b): if the
particle satisfies no gate on an open interval, its position is affine and
its velocity is constant there, exactly equation (1.3). -/
theorem ModifiedDynamicsCertificate.freeFlight_of_no_enabledCollision
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    (i : Fin N) {a b : ℝ≥0} (hab : a < b)
    (hfree : Disjoint (Set.Ioo a b) (ModifiedParticleEnabledTimes certificate i)) :
    ParticleFreeFlightOn certificate.trajectory i (Set.Ioo a b) := by
  apply certificate.freeFlightTrajectory i
  refine ⟨hab, ?_⟩
  rw [← certificate.modifiedParticleEnabledTimes_eq i]
  exact hfree

/-- Definition 3.15(4): collisions of a modified trajectory are exactly the
events already defined in Definition 3.7. -/
abbrev ModifiedDynamicsCertificate.CollisionAt {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0) (t : ℝ≥0) : Prop :=
  Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory t

/-- Definition 3.15(4): overlaps of a modified trajectory are exactly the
events already defined in Definition 3.7. -/
abbrev ModifiedDynamicsCertificate.OverlapAt {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0) (t : ℝ≥0) : Prop :=
  Boltzmann.HardSphere.OverlapAt epsilon certificate.trajectory t

/-- Two certificates with the same raw trajectory are equal; all remaining
fields are propositions. -/
@[ext]
theorem ModifiedDynamicsCertificate.ext {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {z0 : Boltzmann.Configuration d N}
    {first second : ModifiedDynamicsCertificate epsilon Pro z0}
    (htrajectory : first.trajectory = second.trajectory) : first = second := by
  cases first
  cases second
  cases htrajectory
  rfl

/-! ## Well-definedness predicates from Remark 3.16 -/

/-- Existence and trajectory uniqueness for one ambient initial
configuration.  This is a predicate, not a theorem for arbitrary `Pro`. -/
def ModifiedDynamicsWellDefinedAt {d N : ℕ} (epsilon : ℝ)
    (Pro : ModifiedGoverningProperty d N epsilon)
    (z0 : Boltzmann.Configuration d N) : Prop :=
  ∃ certificate : ModifiedDynamicsCertificate epsilon Pro z0,
    ∀ other : ModifiedDynamicsCertificate epsilon Pro z0,
      other.trajectory = certificate.trajectory

/-- The precise almost-everywhere well-definedness claim described in Remark
3.16, recorded as a target predicate over ambient Lebesgue measure. -/
def ModifiedDynamicsWellDefinedAE {d N : ℕ} (epsilon : ℝ)
    (Pro : ModifiedGoverningProperty d N epsilon) : Prop :=
  ∀ᵐ z0 : Boltzmann.Configuration d N ∂volume,
    ModifiedDynamicsWellDefinedAt epsilon Pro z0

/-! ## Flow map and the noninjective flow operator -/

/-- A supplied total realization chooses one certified modified trajectory for
each ambient initial configuration.  Supplying this structure is explicit;
the file does not construct it from an arbitrary governing property. -/
structure ModifiedDynamicsRealization {d N : ℕ} (epsilon : ℝ)
    (Pro : ModifiedGoverningProperty d N epsilon) where
  certificate : ∀ z0 : Boltzmann.Configuration d N,
    ModifiedDynamicsCertificate epsilon Pro z0

/-- A total realization is extensionally determined by its selected
trajectories. -/
@[ext]
theorem ModifiedDynamicsRealization.ext {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {first second : ModifiedDynamicsRealization epsilon Pro}
    (h : ∀ z0, (first.certificate z0).trajectory =
      (second.certificate z0).trajectory) :
    first = second := by
  cases first with
  | mk firstCertificate =>
      cases second with
      | mk secondCertificate =>
          congr
          funext z0
          exact ModifiedDynamicsCertificate.ext (h z0)

/-- Equation (3.3), the modified flow map `H^Pro(t)` on the full ambient
configuration space. -/
def modifiedFlowMap {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0) :
    Boltzmann.Configuration d N → Boltzmann.Configuration d N :=
  fun z0 => (realization.certificate z0).trajectory t

@[simp]
theorem modifiedFlowMap_apply {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0)
    (z0 : Boltzmann.Configuration d N) :
    modifiedFlowMap realization t z0 =
      (realization.certificate z0).trajectory t :=
  rfl

@[simp]
theorem modifiedFlowMap_zero {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (z0 : Boltzmann.Configuration d N) :
    modifiedFlowMap realization 0 z0 = z0 :=
  (realization.certificate z0).initial

/-- The set-theoretic fiber of `H^Pro(t)` above a final configuration. -/
def modifiedFlowPreimageSet {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0) (z : Boltzmann.Configuration d N) :
    Set (Boltzmann.Configuration d N) :=
  {z0 | modifiedFlowMap realization t z0 = z}

/-- A preimage occurring as one summand in equation (3.4). -/
abbrev ModifiedFlowPreimage {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0) (z : Boltzmann.Configuration d N) :=
  {z0 : Boltzmann.Configuration d N // z0 ∈ modifiedFlowPreimageSet realization t z}

@[simp]
theorem mem_modifiedFlowPreimageSet_iff {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {realization : ModifiedDynamicsRealization epsilon Pro}
    {t : ℝ≥0} {z z0 : Boltzmann.Configuration d N} :
    z0 ∈ modifiedFlowPreimageSet realization t z ↔
      modifiedFlowMap realization t z0 = z :=
  Iff.rfl

/-- Package an equality `H^Pro(t)(z0)=z` as an index of the sum in (3.4). -/
def modifiedFlowPreimageOfEq {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {realization : ModifiedDynamicsRealization epsilon Pro}
    {t : ℝ≥0} {z z0 : Boltzmann.Configuration d N}
    (h : modifiedFlowMap realization t z0 = z) :
    ModifiedFlowPreimage realization t z :=
  ⟨z0, h⟩

@[simp]
theorem modifiedFlowPreimageOfEq_val {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {realization : ModifiedDynamicsRealization epsilon Pro}
    {t : ℝ≥0} {z z0 : Boltzmann.Configuration d N}
    (h : modifiedFlowMap realization t z0 = z) :
    (modifiedFlowPreimageOfEq h : Boltzmann.Configuration d N) = z0 :=
  rfl

/-- Summability of every displayed fiber series in equation (3.4).  This is
kept explicit because an arbitrary governing property need not produce finite
fibers. -/
def ModifiedFlowFiberSummable {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E) : Prop :=
  ∀ z : Boltzmann.Configuration d N,
    Summable (fun z0 : ModifiedFlowPreimage realization t z => f z0.1)

/-- Equation (3.4), defined as the exact summable series over all preimages.
No injectivity hypothesis is present: distinct initial configurations in the
same fiber index distinct summands.  The explicit summability input prevents
the fallback semantics of `tsum` for a nonsummable signed series. -/
noncomputable def modifiedFlowOperator {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E)
    (_summable : ModifiedFlowFiberSummable realization t f)
    (z : Boltzmann.Configuration d N) : E :=
  ∑' z0 : ModifiedFlowPreimage realization t z, f z0.1

/-- The defining sum in equation (3.4), exposed for rewriting. -/
theorem modifiedFlowOperator_eq_tsum {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E)
    (summable : ModifiedFlowFiberSummable realization t f)
    (z : Boltzmann.Configuration d N) :
    modifiedFlowOperator realization t f summable z =
      ∑' z0 : ModifiedFlowPreimage realization t z, f z0.1 :=
  rfl

/-- The generalized nonnegative fiber sum.  Extended nonnegative summation
has exact supremum semantics for arbitrary fibers and does not require a
separate signed-series summability premise. -/
noncomputable def modifiedFlowOperatorENNReal {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ≥0∞)
    (z : Boltzmann.Configuration d N) : ℝ≥0∞ :=
  ∑' z0 : ModifiedFlowPreimage realization t z, f z0.1

/-- The defining generalized nonnegative fiber sum. -/
theorem modifiedFlowOperatorENNReal_eq_tsum {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ≥0∞)
    (z : Boltzmann.Configuration d N) :
    modifiedFlowOperatorENNReal realization t f z =
      ∑' z0 : ModifiedFlowPreimage realization t z, f z0.1 :=
  rfl

/-- Every actual preimage contributes its value to the nonnegative flow
operator sum. -/
theorem le_modifiedFlowOperatorENNReal {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ≥0∞)
    {z z0 : Boltzmann.Configuration d N}
    (hpreimage : modifiedFlowMap realization t z0 = z) :
    f z0 ≤ modifiedFlowOperatorENNReal realization t f z := by
  let preimage : ModifiedFlowPreimage realization t z :=
    modifiedFlowPreimageOfEq hpreimage
  simpa [modifiedFlowOperatorENNReal, preimage] using
    (ENNReal.le_tsum (f := fun input : ModifiedFlowPreimage realization t z => f input.1)
      preimage)

/-- Two distinct initial states mapping to the same final state give two
distinct indices in the sum in (3.4). -/
theorem modifiedFlowPreimageOfEq_ne {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {realization : ModifiedDynamicsRealization epsilon Pro}
    {t : ℝ≥0} {z first second : Boltzmann.Configuration d N}
    (hfirst : modifiedFlowMap realization t first = z)
    (hsecond : modifiedFlowMap realization t second = z)
    (hne : first ≠ second) :
    modifiedFlowPreimageOfEq hfirst ≠ modifiedFlowPreimageOfEq hsecond := by
  intro h
  exact hne (congrArg Subtype.val h)

/-- When a noninjective flow has two distinct preimages, equation (3.4)
counts both nonnegative contributions. -/
theorem add_le_modifiedFlowOperatorENNReal_of_two_preimages
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ≥0∞)
    {z first second : Boltzmann.Configuration d N}
    (hfirst : modifiedFlowMap realization t first = z)
    (hsecond : modifiedFlowMap realization t second = z)
    (hne : first ≠ second) :
    f first + f second ≤ modifiedFlowOperatorENNReal realization t f z := by
  classical
  let firstPreimage : ModifiedFlowPreimage realization t z :=
    modifiedFlowPreimageOfEq hfirst
  let secondPreimage : ModifiedFlowPreimage realization t z :=
    modifiedFlowPreimageOfEq hsecond
  have hindices : firstPreimage ≠ secondPreimage :=
    modifiedFlowPreimageOfEq_ne hfirst hsecond hne
  have hsum := ENNReal.sum_le_tsum
    (f := fun input : ModifiedFlowPreimage realization t z => f input.1)
    ({firstPreimage, secondPreimage} : Finset (ModifiedFlowPreimage realization t z))
  simpa [modifiedFlowOperatorENNReal, firstPreimage, secondPreimage, hindices] using hsum

/-! ## General finite-label adapter -/

/-- A configuration indexed by an arbitrary label type. -/
abbrev FiniteLabelConfiguration (d : ℕ) (Label : Type*) :=
  Label → Boltzmann.PhasePoint d

/-- Relabel a generic finite-label configuration by an equivalence with
`Fin N`, implementing Definition 3.15(5). -/
def finiteLabelConfigurationEquiv {d N : ℕ} {Label : Type*}
    (labels : Label ≃ Fin N) :
    FiniteLabelConfiguration d Label ≃ Boltzmann.Configuration d N where
  toFun z i := z (labels.symm i)
  invFun z label := z (labels label)
  left_inv z := by
    funext label
    simp
  right_inv z := by
    funext i
    simp

/-- Map an unordered distinct pair along a label equivalence. -/
def mapDistinctLabelPair {First Second : Type*}
    (labels : First ≃ Second) (pair : DistinctLabelPair First) :
    DistinctLabelPair Second :=
  ⟨Sym2.map labels pair.1, by
    intro hdiag
    exact pair.2 ((Sym2.isDiag_map labels.injective).mp hdiag)⟩

/-- Relabel an unordered distinct generic-label pair by `Label ≃ Fin N`. -/
abbrev reindexDistinctLabelPair {N : ℕ} {Label : Type*}
    (labels : Label ≃ Fin N) (pair : DistinctLabelPair Label) :
    DistinctParticlePair N :=
  mapDistinctLabelPair labels pair

/-- Unordered distinct pairs are invariant under a relabeling equivalence. -/
def distinctLabelPairEquiv {First Second : Type*}
    (labels : First ≃ Second) :
    DistinctLabelPair First ≃ DistinctLabelPair Second where
  toFun := mapDistinctLabelPair labels
  invFun := mapDistinctLabelPair labels.symm
  left_inv pair := by
    apply Subtype.ext
    simp [mapDistinctLabelPair, Sym2.map_map]
  right_inv pair := by
    apply Subtype.ext
    simp [mapDistinctLabelPair, Sym2.map_map]

@[simp]
theorem reindexDistinctLabelPair_mk {N : ℕ} {Label : Type*}
    (labels : Label ≃ Fin N) (first second : Label) (hne : first ≠ second) :
    reindexDistinctLabelPair labels
      ⟨Sym2.mk first second, by simpa using hne⟩ =
      distinctParticlePair (labels first) (labels second) (labels.injective.ne hne) := by
  apply Subtype.ext
  rfl

/-- The canonical adapter for an arbitrary finite label type, using
`Fintype.equivFin`. -/
noncomputable def canonicalFiniteLabelConfigurationEquiv (d : ℕ)
    (Label : Type*) [Fintype Label] :
    FiniteLabelConfiguration d Label ≃
      Boltzmann.Configuration d (Fintype.card Label) :=
  finiteLabelConfigurationEquiv (Fintype.equivFin Label)

/-- A trajectory indexed by an arbitrary finite label type. -/
abbrev FiniteLabelRawTrajectory (d : ℕ) (Label : Type*) :=
  ℝ≥0 → FiniteLabelConfiguration d Label

/-- Relabel a generic finite-label trajectory by an equivalence with
`Fin N`. -/
def finiteLabelTrajectoryEquiv {d N : ℕ} {Label : Type*}
    (labels : Label ≃ Fin N) :
    FiniteLabelRawTrajectory d Label ≃ RawTrajectory d N where
  toFun gamma t := finiteLabelConfigurationEquiv labels (gamma t)
  invFun gamma t := (finiteLabelConfigurationEquiv labels).symm (gamma t)
  left_inv gamma := by
    funext t label
    simp [finiteLabelConfigurationEquiv]
  right_inv gamma := by
    funext t i
    simp [finiteLabelConfigurationEquiv]

/-- A closed history prefix indexed by an arbitrary finite label type. -/
abbrev FiniteLabelTrajectoryHistory (d : ℕ) (Label : Type*) (t : ℝ≥0) :=
  HistoryTime t → FiniteLabelConfiguration d Label

/-- Relabel a generic finite-label history by an equivalence with `Fin N`. -/
def finiteLabelHistoryEquiv {d N : ℕ} {Label : Type*}
    (labels : Label ≃ Fin N) (t : ℝ≥0) :
    FiniteLabelTrajectoryHistory d Label t ≃ TrajectoryHistory d N t where
  toFun history s := finiteLabelConfigurationEquiv labels (history s)
  invFun history s := (finiteLabelConfigurationEquiv labels).symm (history s)
  left_inv history := by
    funext s label
    simp [finiteLabelConfigurationEquiv]
  right_inv history := by
    funext s i
    simp [finiteLabelConfigurationEquiv]

/-- Admissibility of a generic finite-label history is transported exactly
through a label equivalence with `Fin N`. -/
def FiniteLabelHistoryIsAdmissible {d N : ℕ} {Label : Type*}
    (labels : Label ≃ Fin N) (epsilon : ℝ) (t : ℝ≥0)
    (history : FiniteLabelTrajectoryHistory d Label t) : Prop :=
  HistoryIsAdmissible epsilon t (finiteLabelHistoryEquiv labels t history)

/-- A generic finite-label admissible history. -/
abbrev FiniteLabelAdmissibleHistory {d N : ℕ} (Label : Type*)
    (labels : Label ≃ Fin N) (epsilon : ℝ) (t : ℝ≥0) :=
  {history : FiniteLabelTrajectoryHistory d Label t //
    FiniteLabelHistoryIsAdmissible labels epsilon t history}

/-- Definition 3.15(1) with an arbitrary finite label set `Label`. -/
abbrev FiniteLabelModifiedGoverningProperty {d N : ℕ} (Label : Type*)
    (labels : Label ≃ Fin N) (epsilon : ℝ) :=
  (t : ℝ≥0) → FiniteLabelAdmissibleHistory (d := d) Label labels epsilon t →
    DistinctLabelPair Label → Bool

/-- Transport a `Fin N` governing property to any equivalent finite label
set, implementing Definition 3.15(5). -/
def ModifiedGoverningProperty.forLabels {d N : ℕ} {Label : Type*}
    (labels : Label ≃ Fin N) {epsilon : ℝ}
    (Pro : ModifiedGoverningProperty d N epsilon) :
    FiniteLabelModifiedGoverningProperty (d := d) Label labels epsilon :=
  fun t history pair =>
    Pro t ⟨finiteLabelHistoryEquiv labels t history.1, history.2⟩
      (reindexDistinctLabelPair labels pair)

@[simp]
theorem ModifiedGoverningProperty.forLabels_apply {d N : ℕ} {Label : Type*}
    (labels : Label ≃ Fin N) {epsilon : ℝ}
    (Pro : ModifiedGoverningProperty d N epsilon) (t : ℝ≥0)
    (history : FiniteLabelAdmissibleHistory (d := d) Label labels epsilon t)
    (pair : DistinctLabelPair Label) :
    ModifiedGoverningProperty.forLabels labels Pro t history pair =
      Pro t ⟨finiteLabelHistoryEquiv labels t history.1, history.2⟩
        (reindexDistinctLabelPair labels pair) :=
  rfl

end

end Boltzmann.HardSphere
