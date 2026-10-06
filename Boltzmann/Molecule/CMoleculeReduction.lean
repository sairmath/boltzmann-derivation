module

public import Boltzmann.Molecule.Isomorphism
public import Boltzmann.Molecule.TopologicalReduction

/-!
# The C-molecule assertion in Remark 3.9

Remark 3.9 says that an admissible trajectory always has a unique
topological reduction containing only C-atoms.  Uniqueness of a finite
molecule cannot mean literal Lean equality: all five finite identity
carriers may be renamed.  This file therefore states uniqueness up to the
complete carrier-level isomorphism `MoleculeDataIso`.

The assertion is recorded below as the named proposition
`Remark39CMoleculeReductionClaim`; it is not presented as a proved theorem.
The current foundations do not yet construct a finite molecule from an
arbitrary admissible trajectory, nor prove that two C-molecule reduction
certificates reconstruct isomorphic molecule data.  In particular:

* `AdmissibleTrajectoryOn` records a discrete collision-time set, but the
  required finite maximal-piece decomposition has not been constructed;
* Definition 3.8 does not itself relate initial links to a trajectory, while
  `MoleculeDataIso` correctly preserves the initial-link part of Definition
  3.1;
* the printed closed layer windows overlap at times `k * tau`, so exact layer
  reconstruction at a boundary requires an explicit argument or a genericity
  hypothesis.

The surrounding theorems establish the exact logical interface: candidates
carry genuine `TopologicalReduction` certificates, their isomorphism is an
equivalence relation, and existence-and-uniqueness up to isomorphism is
equivalent to the quotient of candidates being nonempty and subsingleton.
No existence or rigidity conclusion is assumed as data or silently derived.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-! ## C-molecule reduction candidates -/

/-- A C-molecule topological reduction of a fixed trajectory with prescribed
highest physical layer `ell`.

The lowest layer, positivity, dimension, molecule well-formedness, and local
trajectory admissibility are inherited without weakening from the stored
`TopologicalReduction` certificate.  Fixing `ell` makes all candidates refer
to the common source interval `[0, ell * tau]`.
-/
structure CMoleculeReductionCandidate (d N ell : ℕ) (epsilon : ℝ)
    (gamma : RawTrajectory d N) (tau : ℝ≥0) where
  data : MoleculeData
  highestLayer_eq : data.layers.bounds.ellHi = ell
  isCMolecule : data.IsCMolecule
  reduction : TopologicalReduction data epsilon gamma tau

namespace CMoleculeReductionCandidate

/-- Every candidate uses the literal fixed trajectory horizon
`[0, ell * tau]`. -/
theorem trajectoryAdmissibleOn_fixedWindow {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (candidate : CMoleculeReductionCandidate d N ell epsilon gamma tau) :
    AdmissibleTrajectoryOn epsilon gamma
      (Set.Icc 0 ((ell : ℝ≥0) * tau)) := by
  simpa [reductionTimeWindow, reductionHorizon,
    candidate.highestLayer_eq] using
      candidate.reduction.trajectoryAdmissible

/-- A candidate is in the paper's ambient dimension. -/
theorem dimension_at_least_two {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (candidate : CMoleculeReductionCandidate d N ell epsilon gamma tau) :
    2 ≤ d :=
  candidate.reduction.dimension_at_least_two

/-- A candidate has positive sphere diameter. -/
theorem epsilon_pos {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (candidate : CMoleculeReductionCandidate d N ell epsilon gamma tau) :
    0 < epsilon :=
  candidate.reduction.epsilon_pos

/-- A candidate has positive layer duration. -/
theorem tau_pos {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (candidate : CMoleculeReductionCandidate d N ell epsilon gamma tau) :
    0 < tau :=
  candidate.reduction.tau_pos

/-- Since the source-facing reduction starts at layer `1`, its prescribed
highest layer is at least `1`. -/
theorem one_le_highestLayer {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (candidate : CMoleculeReductionCandidate d N ell epsilon gamma tau) :
    1 ≤ ell := by
  rw [← candidate.highestLayer_eq,
    ← candidate.reduction.firstLayer_eq_one]
  exact candidate.data.layers.bounds.nonempty

/-- Two candidates represent the same C-molecule reduction when their
complete molecule data are isomorphic.  The reduction certificates
themselves are proof objects and are intentionally not part of the
isomorphism relation.
-/
def Isomorphic {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (first second : CMoleculeReductionCandidate d N ell epsilon gamma tau) :
    Prop :=
  Nonempty (MoleculeDataIso first.data second.data)

theorem isomorphic_refl {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (candidate : CMoleculeReductionCandidate d N ell epsilon gamma tau) :
    candidate.Isomorphic candidate :=
  ⟨MoleculeDataIso.refl candidate.data⟩

theorem isomorphic_symm {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    {first second : CMoleculeReductionCandidate d N ell epsilon gamma tau}
    (h : first.Isomorphic second) : second.Isomorphic first := by
  rcases h with ⟨iso⟩
  exact ⟨iso.symm⟩

theorem isomorphic_trans {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    {first second third :
      CMoleculeReductionCandidate d N ell epsilon gamma tau}
    (hFirstSecond : first.Isomorphic second)
    (hSecondThird : second.Isomorphic third) : first.Isomorphic third := by
  rcases hFirstSecond with ⟨firstIso⟩
  rcases hSecondThird with ⟨secondIso⟩
  exact ⟨firstIso.trans secondIso⟩

end CMoleculeReductionCandidate

/-! ## Uniqueness up to carrier renaming -/

/-- The setoid of C-molecule reduction candidates under exact molecule-data
isomorphism. -/
def cMoleculeReductionSetoid (d N ell : ℕ) (epsilon : ℝ)
    (gamma : RawTrajectory d N) (tau : ℝ≥0) :
    Setoid (CMoleculeReductionCandidate d N ell epsilon gamma tau) where
  r := CMoleculeReductionCandidate.Isomorphic
  iseqv := {
    refl := CMoleculeReductionCandidate.isomorphic_refl
    symm := CMoleculeReductionCandidate.isomorphic_symm
    trans := CMoleculeReductionCandidate.isomorphic_trans
  }

/-- Isomorphism classes of C-molecule topological reductions of the fixed
trajectory and fixed highest layer. -/
abbrev CMoleculeReductionClass (d N ell : ℕ) (epsilon : ℝ)
    (gamma : RawTrajectory d N) (tau : ℝ≥0) :=
  Quotient (cMoleculeReductionSetoid d N ell epsilon gamma tau)

/-- The conclusion asserted in Remark 3.9, with "unique" interpreted as
unique up to exact renaming of all molecule identity carriers.

This is a specification, not a theorem.  Its first conjunct is construction;
its second conjunct is rigidity of any two constructed C-molecule reductions.
Using `MoleculeDataIso` is the literal whole-molecule reading of the remark:
it preserves the initial-link carrier and its endpoint pairs as well as the
dynamical incidence and layer data.  Definition 3.8 supplies no trajectory
semantics for those initial links, however, so this full-data uniqueness is
intentionally unproved and is not yet justified as a reconstruction theorem.
-/
def CMoleculeReductionExistsUniqueUpToIso (d N ell : ℕ)
    (epsilon : ℝ) (gamma : RawTrajectory d N) (tau : ℝ≥0) : Prop :=
  Nonempty (CMoleculeReductionCandidate d N ell epsilon gamma tau) ∧
    ∀ first second : CMoleculeReductionCandidate d N ell epsilon gamma tau,
      first.Isomorphic second

/-- Source-exact formal statement of Remark 3.9 in the paper's ambient
domain.

The proposition is deliberately named `Claim`: no theorem in this file
proves it.  The admissibility premise is on the literal closed interval
`[0, ell * tau]`; positivity and `d ≥ 2` match the ambient hard-sphere
setting and the fields required by `TopologicalReduction`.  In particular,
this proposition adopts the literal whole-`MoleculeData` uniqueness reading;
it does not hide the absent initial-link reconstruction behind a weaker,
link-erasing equivalence.
-/
def Remark39CMoleculeReductionClaim (d N ell : ℕ) (epsilon : ℝ)
    (gamma : RawTrajectory d N) (tau : ℝ≥0) : Prop :=
  2 ≤ d →
    1 ≤ ell →
    0 < epsilon →
    0 < tau →
    AdmissibleTrajectoryOn epsilon gamma
      (Set.Icc 0 ((ell : ℝ≥0) * tau)) →
    CMoleculeReductionExistsUniqueUpToIso d N ell epsilon gamma tau

/-- An already constructed C-molecule reduction supplies the existence half
of the Remark 3.9 conclusion.  This theorem performs no construction from
admissibility alone. -/
theorem cMoleculeReductionExists_of_candidate {d N ell : ℕ}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (candidate : CMoleculeReductionCandidate d N ell epsilon gamma tau) :
    Nonempty (CMoleculeReductionCandidate d N ell epsilon gamma tau) :=
  ⟨candidate⟩

/-- Pairwise isomorphism is exactly uniqueness of the quotient class. -/
theorem cMoleculeReduction_uniqueUpToIso_iff_subsingleton
    {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0} :
    (∀ first second : CMoleculeReductionCandidate d N ell epsilon gamma tau,
      first.Isomorphic second) ↔
      Subsingleton (CMoleculeReductionClass d N ell epsilon gamma tau) := by
  constructor
  · intro hUnique
    constructor
    intro firstClass secondClass
    refine Quotient.inductionOn firstClass (fun first ↦ ?_)
    refine Quotient.inductionOn secondClass (fun second ↦ ?_)
    exact Quotient.sound (hUnique first second)
  · intro hSubsingleton first second
    have hClass :
        (Quotient.mk (cMoleculeReductionSetoid d N ell epsilon gamma tau)
          first : CMoleculeReductionClass d N ell epsilon gamma tau) =
        Quotient.mk (cMoleculeReductionSetoid d N ell epsilon gamma tau)
          second :=
      hSubsingleton.elim _ _
    exact Quotient.exact hClass

/-- Existence and uniqueness up to isomorphism can equivalently be read as
the quotient type of C-molecule reductions being nonempty and subsingleton. -/
theorem cMoleculeReduction_existsUniqueUpToIso_iff_quotient
    {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0} :
    CMoleculeReductionExistsUniqueUpToIso d N ell epsilon gamma tau ↔
      Nonempty (CMoleculeReductionClass d N ell epsilon gamma tau) ∧
        Subsingleton (CMoleculeReductionClass d N ell epsilon gamma tau) := by
  constructor
  · rintro ⟨⟨candidate⟩, hUnique⟩
    exact ⟨⟨Quotient.mk _ candidate⟩,
      cMoleculeReduction_uniqueUpToIso_iff_subsingleton.mp hUnique⟩
  · rintro ⟨hNonempty, hSubsingleton⟩
    constructor
    · rcases hNonempty with ⟨candidateClass⟩
      refine Quotient.inductionOn candidateClass (fun candidate ↦ ?_)
      exact ⟨candidate⟩
    · exact cMoleculeReduction_uniqueUpToIso_iff_subsingleton.mpr
        hSubsingleton

/-- The named Remark 3.9 specification in its equivalent quotient form.  In
particular, this theorem only changes the presentation of the unproved claim;
it does not establish its construction or uniqueness conclusion. -/
theorem remark39CMoleculeReductionClaim_iff_quotient
    {d N ell : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0} :
    Remark39CMoleculeReductionClaim d N ell epsilon gamma tau ↔
      (2 ≤ d →
        1 ≤ ell →
        0 < epsilon →
        0 < tau →
        AdmissibleTrajectoryOn epsilon gamma
          (Set.Icc 0 ((ell : ℝ≥0) * tau)) →
        Nonempty (CMoleculeReductionClass d N ell epsilon gamma tau) ∧
          Subsingleton
            (CMoleculeReductionClass d N ell epsilon gamma tau)) := by
  unfold Remark39CMoleculeReductionClaim
  constructor
  · intro hClaim hd hell hepsilon htau hadmissible
    exact cMoleculeReduction_existsUniqueUpToIso_iff_quotient.mp
      (hClaim hd hell hepsilon htau hadmissible)
  · intro hQuotient hd hell hepsilon htau hadmissible
    exact cMoleculeReduction_existsUniqueUpToIso_iff_quotient.mpr
      (hQuotient hd hell hepsilon htau hadmissible)

end

end Boltzmann.Molecule
