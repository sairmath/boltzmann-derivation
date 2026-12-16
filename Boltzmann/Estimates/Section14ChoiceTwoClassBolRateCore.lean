module

public import Boltzmann.Estimates.Section14TErrorZeroClassRate
public import Boltzmann.Estimates.Section14ExactTGaussianClock
public import Boltzmann.Molecule.Section14GainPackage
public import Boltzmann.HardSphere.ExactDefinition320TFinite
public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Basic.Definition16Sequences

/-!
# The generic package-level (14.28) core (node B5, shared with B6a/B6b)

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177): Points 1--5,
the per-sub-case bound (14.28) and the cutting property (14.30); Proposition
9.8 ((9.84)--(9.85)); Definition 1.6(2) (constants `C` independent of `L`,
`C*` depending on `L`, `epsilon` small depending on `C*`).

`Section14GainCoreStatement d Gamma T beta R` is the statement of the analytic
core of the sub-leading per-class bound, for ANY single-root molecule `M` of
one layer `ell` that carries a Section 14.3 gain package on its Point 4
regularized molecule (`Section14GainPackage`, shared with node B6b):

* the input is `g = f + g_rem` with the two (14.29) bounds (in use:
  `f = f((ell-1) tau)` with the standing bound `R`, and `g_rem` the
  `Before ell` remainder);
* the molecule hypotheses are plain (no exact-`T` membership): no links, the
  single-layer bounds `[ell : ell]`, at most `exactTAtomBound + 1` atoms (true
  for exact `T` and for `T^err` representatives), NoTwo, and the root
  certificates;
* `Section14ClockPrefactor M presentations L Gamma beta T width` is the
  Proposition 9.8 prefactor at the fixed width (for an exact `T`
  representative it is `section14_exactT_subleading_velocity_clock`, verbatim);
* the gain package lives on the copied regular-contact support
  `copiedContactSupport` (the support of `Section14GainPackage.section14_cases`);
* `budget` dominates Definition 7.1's `rho` of `M`, the number `card I` of gain
  blocks and the number `pkg.nonThreeAtoms` of atoms in non-`{3}` pieces of the
  package's tally.

The conclusion is the `Bol^{beta_ell}` bound of the literal single-root class
mass by `|log eps|^{K(1+budget)} (C Delta^{1/9})^n eps^{upsilon card I}` at the
fixed width `Delta = T / L` (`n = atomCount`, the integer good count is
`card I`), with `C` chosen before `L1` and `K`, `epsilon1` after `L`, in the
binder order of the frozen per-class heads.

## Nonclaims

Nothing is proved here: `Section14GainCoreStatement` is the open producer
obligation of node B5 (to be proved from the sided-spine composition of node B4
and the single-atom native estimates). No estimate is assumed by any
declaration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory Kinetic
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence RetainedFixedTopDisintegration
open Boltzmann.Estimates.Section14TErrorZeroClassRate
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The number of atoms of the package's tally that lie in non-`{3}` pieces
(the `{2}` and `{33A}` pieces): the atoms whose clocks are not paid by the
projected clock domain of Proposition 9.8. -/
def nonThreeAtoms {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition94Variables d data.incidence)} {I : Type} [Fintype I]
    (pkg : Section14GainPackage data epsilon support I) : ℕ :=
  ((pkg.tally.steps.filter (fun entry => !decide (data.incidence.PieceIsThree entry.1 entry.2))).map
    (fun entry => entry.2.card)).sum

/-- The copied original regular-contact support of the Point 4 regularized
molecule: the support of the near/far case decomposition
`Section14GainPackage.section14_cases`. -/
def copiedContactSupport (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) :
    Set (Definition94Variables d (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence) :=
  Section14RootSegment.stateCopy (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom) ''
    {state : Definition73AllEdgeRealAssociatedVariables d
        (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence |
      ∀ atom, state ∈ (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
        (presentations atom)).definition73RegularContactStateSet epsilon}

/-- **The Proposition 9.8 prefactor at a fixed width** ((9.84)--(9.85)): for
every speed cap, one `B ≥ 1` dominates the relative-speed product of the
original presentations by the `gamma = beta/(10^5 L)` Gaussian of the bottom
ends, and pays every projected clock domain at the width `width`. For an exact
`T` representative this is `section14_exactT_subleading_velocity_clock`
(with `recollisionCap = Gamma`), verbatim. -/
def Section14ClockPrefactor (M : LabeledMolecule)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (L Gamma : ℕ) (beta T : ℝ) (width : PositiveLayerWidth) : Prop :=
  ∀ speed : ℝ, 0 ≤ speed → ∃ B : ℝ, 1 ≤ B ∧
    (∀ (d : ℕ) (velocity : M.data.incidence.Edge → Velocity d),
      (∀ edge, ‖velocity edge‖ ≤ speed) →
      (∀ atom : M.data.incidence.Atom,
        ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
            ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
          ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
            ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
      (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
        velocity ((presentations atom).bottomEdgeAtSlot slot) =
          velocity ((presentations atom).topEdgeAtSlot slot)) →
      (∏ atom : M.data.incidence.Atom,
        (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
          velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        B * Real.exp ((beta / (100000 * (L : ℝ))) *
          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
    ∀ (scale K : ℝ), 1 ≤ scale → 0 ≤ K →
      (M.data.incidence.atomCount : ℝ) ≤ scale ^ K → (width.1 : ℝ)⁻¹ ≤ scale →
      ∀ omitted : Finset M.data.incidence.Atom,
        ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
          M.data.layers width omitted) ≤
          ENNReal.ofReal ((1 + 2 * speed) ^ M.definition71Rho *
            (Real.exp (32 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
              (1 + 8 * (Gamma : ℝ))) ^ 3)) ^ M.definition71Rho *
            (Real.exp (64 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
                (1 + 8 * (Gamma : ℝ))) ^ 3) *
              (4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
              Real.sqrt (100000 * T / beta) * Real.sqrt (width.1 : ℝ)) ^ M.data.incidence.atomCount *
            scale ^ ((K + 1) * (omitted.card : ℝ)))

/-- **The generic package-level (14.28) core.** There are a constant `C > 0`
chosen before the layer bound `L1`, and a log power `K L` and a threshold
`epsilon1 L` chosen after `L`, such that: for every dimension-compatible block
with `p.L = L`, `p.Gamma = Gamma`, `p.epsilon ≤ epsilon1 L` and `L tau ≤ T`,
every layer `ell ∈ [1, L]`, every input split `g = f + g_rem` with the two
(14.29) bounds, every single-root molecule `M` of the single layer `[ell : ell]`
with no links, at most `exactTAtomBound + 1` atoms and NoTwo, every
presentation family with the Proposition 9.8 prefactor at the width
`Delta = T / L`, every gain package on the copied contact support of its Point
4 regularized molecule, and every `budget` dominating Definition 7.1's `rho`,
`card I` and the non-`{3}` atoms of the package's tally, the `Bol^{beta_ell}`
norm of the single-root class mass is at most
`|log eps|^{K(1+budget)} (C Delta^{1/9})^n eps^{upsilon card I}`. -/
def Section14GainCoreStatement (d Gamma : ℕ) (T beta R : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      (L.1 : ℝ) * (p.tau.1 : ℝ) ≤ T →
      ∀ (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L)
        (f remainder : Boltzmann.PhasePoint d → ℝ), Measurable f → Measurable remainder →
        bolNormReal beta f ≤ ENNReal.ofReal R →
        bolNormReal (Boltzmann.layerBeta p.L beta (ell - 1)) remainder ≤
          ENNReal.ofReal (p.epsilon ^ Boltzmann.layerTheta p.L d (ell - 1)) →
      ∀ (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
        (connected : ∀ line : M.data.incidence.Line,
          HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
            HardSphere.definition57ExactComponentOfLine M line)
        (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0),
        M.data.layers.bounds =
          (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTBounds →
        M.data.incidence.atomCount ≤
          (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound + 1 →
        M.data.incidence.NoTwoOvSegments →
      ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
        (width : PositiveLayerWidth), (width.1 : ℝ) = T / (L.1 : ℝ) →
        Section14ClockPrefactor M presentations p.L Gamma beta T width →
      ∀ (I : Type) [Fintype I]
        (pkg : Section14GainPackage (M.section14RegularizedData uniqueRoot connected hasAtom noLinks)
          p.epsilon (copiedContactSupport M uniqueRoot connected hasAtom noLinks presentations (d := d)
            p.epsilon) I)
        (budget : ℕ), M.definition71Rho ≤ budget → Fintype.card I ≤ budget →
        nonThreeAtoms pkg ≤ budget →
        bolNorm (Boltzmann.layerBeta p.L beta ell)
            (singleRootClassMass M uniqueRoot connected hasAtom p.epsilon p.tau
              (fun z => f z + remainder z)) ≤
          ENNReal.ofReal (|Real.log p.epsilon| ^ (K L * (1 + (budget : ℝ))) *
            (C * (T / (L.1 : ℝ)) ^ ((1 : ℝ) / 9)) ^ M.data.incidence.atomCount *
            p.epsilon ^ (initialLinkUpsilon d * (Fintype.card I : ℝ)))

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
