module

public import Boltzmann.Molecule.DisjointUnionAtomFreeSummand
public import Boltzmann.Molecule.Proposition325ExactRootFiberEnumerationBoundary

/-!
# Conditional atom-free obstruction in a fixed Definition-3.20 root fiber

This file iterates the canonically fresh-labeled atom-free-line coproduct.
At every finite stage the line count is the source line count plus the stage
index, the layer bounds are unchanged, and the literal root-label carrier is
unchanged.  Definition 3.3 equivalence preserves the cardinality of the line
carrier, so the resulting quotient classes are pairwise distinct.

Representative transport is conditional on one
`AtomFreeSummandPreservesClusterData` witness at every stage and on a strict
multi-layer interval.  Under exactly those hypotheses, the construction gives
an injection from the natural numbers into one fixed regular-`F` root fiber.
It therefore conditionally obstructs a finite enumeration of that fiber and,
with the literal root-bound premise used by equation (3.17), conditionally
obstructs the current exact root-fiber class-enumeration package.

The cluster witnesses are not constructed here.  In particular, this file
does not establish that any representative admits the iterated atom-free
extension, does not unconditionally decide whether the fixed root fibers in
the paper are finite, and does not refute Proposition 3.25.  The
singleton-layer case is excluded for a mathematical reason: the new empty
line would occur in the only physical layer without crossing it or meeting an
atom, contrary to Definition 3.20(1b).

The two library presentations of the regular fixed-root fiber are related by
an explicit equivalence below.  No implementation-level definitional equality
is silently used at the public boundary.

Paper map: Definition 3.1(2), printed pages 25--26, supplies the particle-line
carrier; Definition 3.3, printed page 26, supplies the equivalence relation
and preserves root labels; Definition 3.6(2), printed page 27, supplies the
particle-line count `|M|_p`; Definitions 3.18--3.20, printed pages 31--32,
supply occurring and crossing lines and the four representative clauses; and
equation (3.17), printed page 34, restricts the regular-`F` sum to the literal
condition `r(M) = H`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace LabeledMolecule

/-- Iteratively adjoin canonically fresh-labeled atom-free non-root lines. -/
def withAtomFreeFreshLines (M : LabeledMolecule) : ℕ → LabeledMolecule
  | 0 => M
  | n + 1 => (withAtomFreeFreshLines M n).withAtomFreeFreshLine

@[simp]
theorem withAtomFreeFreshLines_zero (M : LabeledMolecule) :
    M.withAtomFreeFreshLines 0 = M :=
  rfl

@[simp]
theorem withAtomFreeFreshLines_succ (M : LabeledMolecule) (n : ℕ) :
    M.withAtomFreeFreshLines (n + 1) =
      (M.withAtomFreeFreshLines n).withAtomFreeFreshLine :=
  rfl

/-- One atom-free coproduct increases the exact line-carrier cardinality by
one. -/
@[simp]
theorem withAtomFreeFreshLine_lineCount (M : LabeledMolecule) :
    M.withAtomFreeFreshLine.data.incidence.lineCount =
      M.data.incidence.lineCount + 1 :=
  rfl

/-- The iterated construction has exactly the source line count plus the
iteration index. -/
@[simp]
theorem withAtomFreeFreshLines_lineCount (M : LabeledMolecule) (n : ℕ) :
    (M.withAtomFreeFreshLines n).data.incidence.lineCount =
      M.data.incidence.lineCount + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [withAtomFreeFreshLines_succ, withAtomFreeFreshLine_lineCount, ih]
      omega

/-- Iterating the atom-free coproduct leaves the complete layer interval
unchanged. -/
@[simp]
theorem withAtomFreeFreshLines_bounds (M : LabeledMolecule) (n : ℕ) :
    (M.withAtomFreeFreshLines n).data.layers.bounds =
      M.data.layers.bounds := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [withAtomFreeFreshLines_succ]
      exact (MoleculeData.withAtomFreeLine_bounds
        (M.withAtomFreeFreshLines n).data).trans ih

/-- Every iteration preserves the literal finite root-label carrier. -/
@[simp]
theorem withAtomFreeFreshLines_rootLabelSet (M : LabeledMolecule) (n : ℕ) :
    (M.withAtomFreeFreshLines n).labels.rootLabelSet
        (M.withAtomFreeFreshLines n).data.layers =
      M.labels.rootLabelSet M.data.layers := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [withAtomFreeFreshLines_succ,
        withAtomFreeFreshLine_rootLabelSet, ih]

/-- The exact sequence-indexed cluster premise that remains to be
constructed.  It is deliberately a proposition, not an instance or an
implicit assumption. -/
def IteratedAtomFreeSummandPreservesClusterData
    (M : LabeledMolecule) : Prop :=
  ∀ n : ℕ,
    (M.withAtomFreeFreshLines n).data.AtomFreeSummandPreservesClusterData
      (M.withAtomFreeFreshLines n).wellFormed
      (M.withAtomFreeFreshLines (n + 1)).wellFormed

/-- A finite target stage requires cluster preservation only at its preceding
stages. -/
theorem isFRepresentative_withAtomFreeFreshLines_of_atomFreeSummandPreservesClusterDataUpTo
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hM : MoleculeData.IsFRepresentative parameters M) (n : ℕ)
    (hagrees : ∀ k : ℕ, k < n →
      (M.withAtomFreeFreshLines k).data.AtomFreeSummandPreservesClusterData
        (M.withAtomFreeFreshLines k).wellFormed
        (M.withAtomFreeFreshLines (k + 1)).wellFormed) :
    MoleculeData.IsFRepresentative parameters
      (M.withAtomFreeFreshLines n) := by
  induction n with
  | zero => exact hM
  | succ n ih =>
      apply
        isFRepresentative_withAtomFreeFreshLine_of_atomFreeSummandPreservesClusterData
      · simpa only [withAtomFreeFreshLines_bounds] using hlt
      · exact hagrees n (Nat.lt_succ_self n)
      · exact ih fun k hk ↦ hagrees k (Nat.lt_succ_of_lt hk)

/-- A compatible cluster-preservation witness at every stage transports one
regular-`F` representative through the whole atom-free sequence. -/
theorem isFRepresentative_withAtomFreeFreshLines_of_iteratedAtomFreeSummandPreservesClusterData
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.IteratedAtomFreeSummandPreservesClusterData)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    ∀ n : ℕ, MoleculeData.IsFRepresentative parameters
      (M.withAtomFreeFreshLines n) := by
  intro n
  exact
    isFRepresentative_withAtomFreeFreshLines_of_atomFreeSummandPreservesClusterDataUpTo
    parameters M hlt hM n fun k _ ↦ hagrees k

end LabeledMolecule

/-- Definition 3.3 equivalence preserves the exact cardinality of the line
carrier.  This is the explicit representation bridge used to distinguish the
iterated quotient classes. -/
theorem lineCount_eq_of_labeledMoleculeEquivalent
    {source target : LabeledMolecule}
    (h : LabeledMoleculeEquivalent source target) :
    source.data.incidence.lineCount =
      target.data.incidence.lineCount := by
  rcases h with ⟨iso⟩
  simpa only [Identity.card] using
    Fintype.card_congr iso.dataIso.incidenceIso.lineEquiv

/-- Explicit equivalence between the original fixed-`F` fiber presentation
and the generic root-fiber presentation used by the exact Proposition-3.25
boundary. -/
def definition320FFiberEquivDefinition320RootFiber
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :
    Definition320FFiber parameters H ≃
      Definition320RootFiber
        (MoleculeData.IsFRepresentative parameters) H :=
  { toFun := fun fiber ↦ ⟨fiber.1, fiber.2⟩
    invFun := fun fiber ↦ ⟨fiber.1, fiber.2⟩
    left_inv := by
      intro fiber
      cases fiber
      rfl
    right_inv := by
      intro fiber
      cases fiber
      rfl }

namespace LabeledMolecule

/-- The Definition-3.20 quotient class at one stage of the atom-free
sequence. -/
def iteratedAtomFreeFClass
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.IteratedAtomFreeSummandPreservesClusterData)
    (hM : MoleculeData.IsFRepresentative parameters M)
    (n : ℕ) : Definition320F parameters :=
  Quotient.mk _ ⟨M.withAtomFreeFreshLines n,
    isFRepresentative_withAtomFreeFreshLines_of_iteratedAtomFreeSummandPreservesClusterData
      parameters M hlt hagrees hM n⟩

/-- Increasing line count makes the quotient classes in the atom-free
sequence pairwise distinct. -/
theorem iteratedAtomFreeFClass_injective
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.IteratedAtomFreeSummandPreservesClusterData)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    Function.Injective
      (iteratedAtomFreeFClass parameters M hlt hagrees hM) := by
  intro n m hclasses
  have hequivalent := Quotient.exact hclasses
  have hcount := lineCount_eq_of_labeledMoleculeEquivalent hequivalent
  simpa only [withAtomFreeFreshLines_lineCount, Nat.add_left_cancel_iff]
    using hcount

/-- Every class in the atom-free sequence has the source's literal root-label
carrier. -/
theorem classRootLabelSet_iteratedAtomFreeFClass
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.IteratedAtomFreeSummandPreservesClusterData)
    (hM : MoleculeData.IsFRepresentative parameters M)
    (n : ℕ) :
    classRootLabelSet
        (iteratedAtomFreeFClass parameters M hlt hagrees hM n) =
      M.labels.rootLabelSet M.data.layers := by
  exact withAtomFreeFreshLines_rootLabelSet M n

/-- The atom-free class sequence placed in the original fixed-`F` fiber. -/
def iteratedAtomFreeFFiberSequence
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.IteratedAtomFreeSummandPreservesClusterData)
    (hM : MoleculeData.IsFRepresentative parameters M)
    (n : ℕ) :
    Definition320FFiber parameters
      (M.labels.rootLabelSet M.data.layers) :=
  ⟨iteratedAtomFreeFClass parameters M hlt hagrees hM n,
    classRootLabelSet_iteratedAtomFreeFClass
      parameters M hlt hagrees hM n⟩

/-- The fixed-fiber sequence remains injective after retaining its root-set
certificate. -/
theorem iteratedAtomFreeFFiberSequence_injective
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.IteratedAtomFreeSummandPreservesClusterData)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    Function.Injective
      (iteratedAtomFreeFFiberSequence parameters M hlt hagrees hM) := by
  intro n m hfiber
  apply iteratedAtomFreeFClass_injective parameters M hlt hagrees hM
  exact congrArg Subtype.val hfiber

/-- Conditional infinitude of the original fixed-`F` fiber presentation. -/
theorem definition320FFiber_infinite_of_iteratedAtomFreeSummandPreservesClusterData
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.IteratedAtomFreeSummandPreservesClusterData)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    Infinite
      (Definition320FFiber parameters
        (M.labels.rootLabelSet M.data.layers)) :=
  Infinite.of_injective
    (iteratedAtomFreeFFiberSequence parameters M hlt hagrees hM)
    (iteratedAtomFreeFFiberSequence_injective
      parameters M hlt hagrees hM)

/-- The same conditional infinitude statement on the generic root-fiber
presentation used by the exact Proposition-3.25 boundary. -/
theorem definition320RootFiber_infinite_of_iteratedAtomFreeSummandPreservesClusterData
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.IteratedAtomFreeSummandPreservesClusterData)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    Infinite
      (Definition320RootFiber
        (MoleculeData.IsFRepresentative parameters)
        (M.labels.rootLabelSet M.data.layers)) := by
  let sequence := fun n ↦
    definition320FFiberEquivDefinition320RootFiber parameters
      (M.labels.rootLabelSet M.data.layers)
      (iteratedAtomFreeFFiberSequence parameters M hlt hagrees hM n)
  exact Infinite.of_injective sequence fun n m hnm ↦
    iteratedAtomFreeFFiberSequence_injective parameters M hlt hagrees hM
      ((definition320FFiberEquivDefinition320RootFiber parameters
        (M.labels.rootLabelSet M.data.layers)).injective hnm)

/-- The corrected regular-`F` fiber used by Proposition 3.25 is conditionally
infinite at the source's unchanged literal root carrier. -/
theorem proposition325FRootFiber_infinite_of_iteratedAtomFreeSummandPreservesClusterData
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.IteratedAtomFreeSummandPreservesClusterData)
    (hM : MoleculeData.IsFRepresentative (parameters.fParameters ell) M) :
    Infinite
      (Proposition325FRootFiber parameters ell
        (M.labels.rootLabelSet M.data.layers)) :=
  definition320RootFiber_infinite_of_iteratedAtomFreeSummandPreservesClusterData
    (parameters.fParameters ell) M hlt hagrees hM

/-- A finite enumeration of this exact regular-`F` root fiber is impossible
under the same explicit iterated cluster premise. -/
theorem no_finiteEnumeration_definition320RootFiber_of_iteratedAtomFreeSummandPreservesClusterData
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.IteratedAtomFreeSummandPreservesClusterData)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    FiniteEnumeration
        (Definition320RootFiber
          (MoleculeData.IsFRepresentative parameters)
          (M.labels.rootLabelSet M.data.layers)) →
      False := by
  intro enumeration
  letI : Fintype
      (Definition320RootFiber
        (MoleculeData.IsFRepresentative parameters)
        (M.labels.rootLabelSet M.data.layers)) :=
    Fintype.ofEquiv (Fin enumeration.card) enumeration.equiv
  exact
    (definition320RootFiber_infinite_of_iteratedAtomFreeSummandPreservesClusterData
      parameters M hlt hagrees hM).false

/-- Conditional obstruction to the exact fixed-root class-enumeration package
at the literal regular-`F` carrier of the source representative. -/
theorem not_proposition325ExactRootFiberClassEnumerations_of_iteratedAtomFreeSummandPreservesClusterData
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hagrees : M.IteratedAtomFreeSummandPreservesClusterData)
    (hM : MoleculeData.IsFRepresentative (parameters.fParameters ell) M)
    (hrootBound : M.labels.rootLabelSet M.data.layers ⊆
      paperParticleLabelSet (parameters.A ell.1)) :
    Proposition325ExactRootFiberClassEnumerations parameters → False := by
  intro classes
  exact
    no_finiteEnumeration_definition320RootFiber_of_iteratedAtomFreeSummandPreservesClusterData
      (parameters.fParameters ell) M hlt hagrees hM
      (classes.f ell ⟨M.labels.rootLabelSet M.data.layers, hrootBound⟩)

end LabeledMolecule

end

end Boltzmann.Molecule
