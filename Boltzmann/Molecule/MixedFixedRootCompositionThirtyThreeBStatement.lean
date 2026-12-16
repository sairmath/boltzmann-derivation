module

public import Boltzmann.Molecule.MixedFixedRootCompositionStatement
public import Boltzmann.Molecule.Definition93OpposedCCNativeBoundaryProfile
public import Boltzmann.Molecule.Definition93OriginalCrossBottomNativeBoundaryProfile
public import Boltzmann.Molecule.Definition93OriginalCrossTopBoundaryMarginal

/-!
# The two-sided `{33B}` leaf: statement

Locked arXiv:2408.07818v3, Definition 7.3 and (7.6) (printed pp. 64–65),
Definitions 8.3, 8.11 and 8.12, Proposition 8.14 (pp. 68–72), and
Proposition 9.3(2) with its three serial cases (pp. 79–81): the higher atom
`F` of a C–C `{33B}` molecule has one fixed TOP end, the lower atom `G` one
fixed BOTTOM end, and `I_M(Q)` is a function of both fixed ends.

## The leaf kernel

`Geometry L` records, for a two-atom leaf `L`, the literal hypotheses of the
existing explicit P9.3(2) source theorems in one of the three serial cases:

* `bothSerial` (printed Case 1): both fixed ends serial with the bond
  (`OpposedCCNativeBoundaryProfile`);
* `topSerial` (printed Case 2): only the fixed top serial with the bond
  (`OriginalCrossBottomNativeBoundaryProfile`);
* `bottomSerial` (the reflected Case 2): only the fixed bottom serial with
  the bond (`OriginalCrossTopActualDensityGain`, at its swapped presentation).

`Geometry.leafIntegral` is the explicit native density of that theorem at
EVERY fixed tuple and every nonnegative test: both signed clocks, both
native perpendicular integrals, the inverse clock-gap Jacobian and the
velocity powers. It is not an almost-everywhere representative.

This file contains definitions only; the kernel form of the leaf, its laws and
the extended co-spine are in the later `ThirtyThreeB` files.

## Nonclaims

The printed Case 3 (neither fixed end serial with the bond) is not a
constructor of `Geometry`: its existing explicit identity
(`OriginalNonserialCCJointBoundaryDensity`) holds only for tests supported
in the (9.23) separated domain and for small epsilon, and it is treated
separately (`NonserialGeometry`). No estimate, no signed statement and no
claim about other cases is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart GeneralCutRawStateRecovery
open scoped ENNReal

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## The serial geometry of a `{33B}` leaf -/

/-- The three serial cases of a two-atom C–C leaf with the fixed top at the
higher atom `F` and the fixed bottom at the lower atom `G`. Each constructor
carries exactly the hypotheses of the corresponding existing source
theorem; nothing analytic is a field. -/
inductive Geometry (L : MoleculeData) (lwf : L.WellFormed) : Type
  /-- Printed Case 1: both fixed ends serial with the bond. -/
  | bothSerial (F G : L.incidence.Atom) (different : F ≠ G)
      (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
      (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
      (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
      (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
      (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
      (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
      (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 0)
      (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
      (hCF : L.incidence.atomKind F = .C) (hCG : L.incidence.atomKind G = .C) :
      Geometry L lwf
  /-- Printed Case 2: only the fixed top is serial with the bond. -/
  | topSerial (F G : L.incidence.Atom) (different : F ≠ G)
      (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
      (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
      (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
      (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
      (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
      (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
      (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
      (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
      (hCF : L.incidence.atomKind F = .C) (hCG : L.incidence.atomKind G = .C) :
      Geometry L lwf
  /-- Reflected Case 2: only the fixed bottom is serial with the bond. -/
  | bottomSerial (F G : L.incidence.Atom) (different : F ≠ G)
      (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
      (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
      (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
      (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
      (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
      (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
      (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
      (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
      (hCF : L.incidence.atomKind F = .C) (hCG : L.incidence.atomKind G = .C) :
      Geometry L lwf

/-! ## The explicit leaf kernel -/

/-- The swapped presentation of the reflected Case 2, chosen once from the
existing theorem; it differs from the given family only at `G`. -/
def swappedWitness {L : MoleculeData} (lwf : L.WellFormed) (F G : L.incidence.Atom)
    (different : F ≠ G) (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
    (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
    (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (hCF : L.incidence.atomKind F = .C) (hCG : L.incidence.atomKind G = .C) :
    L.incidence.Definition73AtomBranchPresentationFamily :=
  Classical.choose (OriginalCrossTopBoundaryMarginal.exists_swapped_presentation_and_native_marginal
    L lwf F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty hCF hCG)

theorem swappedWitness_secondBond {L : MoleculeData} (lwf : L.WellFormed) (F G : L.incidence.Atom)
    (different : F ≠ G) (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
    (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
    (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (hCF : L.incidence.atomKind F = .C) (hCG : L.incidence.atomKind G = .C) :
    (swappedWitness lwf F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG G).topEdgeAtSlot 0 = bond :=
  (Classical.choose_spec (OriginalCrossTopBoundaryMarginal.exists_swapped_presentation_and_native_marginal
    L lwf F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty hCF hCG)).2.2.2.choose

/-- **The explicit `{33B}` leaf integral** `I_L(P)` at the fixed tuple
`fixed`: the native density of the existing P9.3(2) source theorem of the
serial case, at the canonical schedule. Both unnormalized radius factors are
retained, as in the unnormalized leaf source. -/
def Geometry.leafIntegral {L : MoleculeData} {lwf : L.WellFormed} (g : Geometry L lwf)
    (d : ℕ) (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (fixed : Definition73FixedPhaseConfiguration d L.incidence)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  match g with
  | .bothSerial F G different exhaustive presentations bond bondForm uniqueBond _firstBond
      secondBond fixed_shape noEmpty _hCF _hCG =>
      OpposedCCNativeBoundaryProfile.nativeBoundaryDensity L lwf F G different exhaustive
        presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
        (canonicalSchedule lwf) epsilon omega0 P fixed
  | .topSerial F G different exhaustive presentations bond bondForm uniqueBond _firstBond
      secondBond fixed_shape noEmpty _hCF _hCG =>
      OriginalCrossBottomNativeBoundaryProfile.nativeBoundaryDensity L lwf F G different
        exhaustive presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
        (canonicalSchedule lwf) epsilon omega0 P fixed
  | .bottomSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      OriginalCrossTopActualDensityGain.nativeBoundaryDensity L lwf F G different exhaustive
        presentations
        (swappedWitness lwf F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty hCF hCG)
        bond bondForm uniqueBond
        (swappedWitness_secondBond lwf F G different exhaustive presentations bond bondForm
          uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG)
        fixed_shape noEmpty (canonicalSchedule lwf) epsilon omega0 P fixed

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
