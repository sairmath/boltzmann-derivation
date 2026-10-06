module

public import Boltzmann.HardSphere.Equation588OriginalFullSourceEquiv
public import Boltzmann.HardSphere.Section5FullSourceDeletion
public import Boltzmann.HardSphere.ExactDefinition320FRootFiberFinite

/-!
# Coefficient-one reindexing of the original full nested geometric weight

Every full source has an actual complete O-deletion, constructed by the
existing normalization theorem. Evaluate the original marked source steps,
joint prior, literal forest, original densities and nonroot integrals.
The proved full-source bijection evaluates each target fiber to ONE term.

The target term here is the nested source evaluation at its proved unique
preimage. It is NOT identified with the single whole-molecule geometric
operator: that additionally needs the remaining reverse support and
legitimate joint-integral transports in (5.90)--(5.94).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation588OriginalFullWeightedReindexing
open Classical Boltzmann.Molecule
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Equation588OriginalFullSourceEquiv
open scoped BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (selectors : Sections parameters)

local notation "FullTarget" =>
  {target : Proposition325SourceExactFRootFiber parameters ell H // targetIsFull target}

private instance sourceFinite : Finite {choice : SourceChoice selectors ell.1 H //
  ∀ piece, ((sequence selectors choice).pieces piece).1.data.IsFull} := by
  letI := sourceChoice_finite selectors ell.1 H
  infer_instance
private instance sourceFintype : Fintype {choice : SourceChoice selectors ell.1 H //
  ∀ piece, ((sequence selectors choice).pieces piece).1.data.IsFull} := Fintype.ofFinite _
private instance targetFintype : Fintype FullTarget := Fintype.ofFinite _

variable (boundaries : ∀ roots (leaf : Equation571InitialForestSummand roots),
    leaf.Edge → InitialLinkBoundaryConvention)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)

/-- The complete original nested weight with its original literal forest
and ACTUAL constructed deletions. There is no deletion-family, summability,
integrability, compatibility or nonzero-weight premise. -/
def fullSourceWeight (choice : {choice : SourceChoice selectors ell.1 H //
  ∀ piece, ((sequence selectors choice).pieces piece).1.data.IsFull}) (phases : LabelConfiguration d H) : ℝ :=
  Section5GeometricMixedSourceWeight.iteratedSourceWeight (sequence selectors choice.1)
    (Section15StructuralEngine.section5FullSourcePieceDeletion
      (Section15StructuralSequence.ofRegular (sequence selectors choice.1)) choice.2)
    hd positive tau fA (forest selectors choice.1)
    (boundaries _ (forest selectors choice.1)) false ell.1 le_rfl
    (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (sequence selectors choice.1) phases)

variable (terminalCap : H.card ≤ parameters.A ell.1)

/-- One nested weight per original full target class, using its proved
unique original full preimage. No whole-molecule operator identity is
asserted by this definition. -/
def targetNestedWeight (target : FullTarget) (phases : LabelConfiguration d H) : ℝ :=
  fullSourceWeight selectors boundaries hd positive tau fA
    ((fullSourceEquivTarget selectors terminalCap).symm target) phases

/-- The actual finite fiber contains exactly the unique original full
source, as an equality of original source-index finsets. -/
theorem full_fiber_eq_singleton (target : FullTarget) :
    Finset.univ.filter (fun choice : {choice : SourceChoice selectors ell.1 H //
  ∀ piece, ((sequence selectors choice).pieces piece).1.data.IsFull} => glued selectors terminalCap choice.1 = target.1) =
      {((fullSourceEquivTarget selectors terminalCap).symm target)} := by
  ext choice
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  change (fullSourceEquivTarget selectors terminalCap choice).1 = target.1 ↔ _
  constructor
  · intro equal
    exact (fullSourceEquivTarget selectors terminalCap).injective
      ((Subtype.ext equal).trans ((fullSourceEquivTarget selectors terminalCap).apply_symm_apply target).symm)
  · intro equal
    subst choice
    exact congrArg Subtype.val ((fullSourceEquivTarget selectors terminalCap).apply_symm_apply target)

/-- The COMPLETE actual original weighted fiber has coefficient ONE. No
unsigned positivity, cancellation or assumed equality of different source
weights is used: there is exactly one original source in this fiber. -/
theorem full_weighted_fiber (target : FullTarget) (phases : LabelConfiguration d H) :
    (∑ choice ∈ Finset.univ.filter
      (fun choice : {choice : SourceChoice selectors ell.1 H //
  ∀ piece, ((sequence selectors choice).pieces piece).1.data.IsFull} => glued selectors terminalCap choice.1 = target.1),
      fullSourceWeight selectors boundaries hd positive tau fA choice phases) =
        targetNestedWeight selectors boundaries hd positive tau fA terminalCap target phases := by
  rw [full_fiber_eq_singleton selectors terminalCap, Finset.sum_singleton]
  rfl

/-- Reindex the ENTIRE original full source sum over ALL original full
targets, with one complete nested geometric weight per target. This closes
the full-domain multiplicity step, retaining every original integral. -/
theorem full_source_sum_eq_target_sum (phases : LabelConfiguration d H) :
    (∑ choice : {choice : SourceChoice selectors ell.1 H //
  ∀ piece, ((sequence selectors choice).pieces piece).1.data.IsFull}, fullSourceWeight selectors boundaries hd positive tau fA choice phases) =
      ∑ target : FullTarget,
        targetNestedWeight selectors boundaries hd positive tau fA terminalCap target phases := by
  symm
  exact (fullSourceEquivTarget selectors terminalCap).symm.sum_comp
    (fun choice => fullSourceWeight selectors boundaries hd positive tau fA choice phases)

end
end Boltzmann.HardSphere.Equation588OriginalFullWeightedReindexing
