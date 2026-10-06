module

public import Boltzmann.Molecule.Definition73EdgeOutputDecomposition
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Extension.Linear

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: a finite atom schedule respecting the parent order

The paper's atom order is not the numerical layer order: a child may occupy
the same layer as its parent.  The exact strict relation already present in
the molecule API is `Precedes child parent`.  On the finite atom carrier,
`ParentAcyclic` makes this relation a strict partial order.  Szpilrajn's
order-extension theorem, followed by the increasing enumeration of a finite
linear order, therefore supplies an explicit equivalence

`Fin M.atomCount ≃ M.Atom`

whose indices increase from children to parents.

The linearization itself needs only `ParentAcyclic`.  It fixes one
noncomputably chosen extension; no uniqueness, naturality, isomorphism
invariance, or equality between different schedules is asserted.
`LinePathWellFormed`
enters below precisely when literal Definition 7.3 input/output coordinates
are decoded as a `ParentVia` bond.  No chronological phase-time order,
measure, kernel, atom-sector product, or `Delta_n` claim is made here.
-/

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace RawIncidence

variable {M : RawIncidence}

/-- A finite enumeration of the atom carrier whose indices strictly increase
along the paper relation `Precedes child parent`.

The `Equiv` is retained explicitly so enumeration and uniqueness facts never
depend on a quotient or on an implicit choice of atom representatives. -/
structure Definition73AtomLinearization (M : RawIncidence) where
  atomAt : Fin M.atomCount ≃ M.Atom
  index_lt_of_precedes :
    ∀ {child parent : M.Atom}, M.Precedes child parent →
      atomAt.symm child < atomAt.symm parent

namespace Definition73AtomLinearization

/-- The unique schedule index of an atom. -/
def indexOf (schedule : M.Definition73AtomLinearization) (atom : M.Atom) :
    Fin M.atomCount :=
  schedule.atomAt.symm atom

@[simp]
theorem atomAt_indexOf (schedule : M.Definition73AtomLinearization)
    (atom : M.Atom) :
    schedule.atomAt (schedule.indexOf atom) = atom :=
  schedule.atomAt.apply_symm_apply atom

@[simp]
theorem indexOf_atomAt (schedule : M.Definition73AtomLinearization)
    (index : Fin M.atomCount) :
    schedule.indexOf (schedule.atomAt index) = index :=
  schedule.atomAt.symm_apply_apply index

/-- Distinct atoms have distinct schedule indices. -/
theorem indexOf_injective (schedule : M.Definition73AtomLinearization) :
    Function.Injective schedule.indexOf :=
  schedule.atomAt.symm.injective

/-- Every atom occurs at a unique schedule index. -/
theorem existsUnique_atomAt (schedule : M.Definition73AtomLinearization)
    (atom : M.Atom) :
    ∃! index : Fin M.atomCount, schedule.atomAt index = atom := by
  refine ⟨schedule.indexOf atom, schedule.atomAt_indexOf atom, ?_⟩
  intro index hindex
  rw [← hindex]
  exact (schedule.indexOf_atomAt index).symm

/-- The stored strict-order law in source-facing `indexOf` notation. -/
theorem indexOf_lt_of_precedes
    (schedule : M.Definition73AtomLinearization)
    {child parent : M.Atom} (hprecedes : M.Precedes child parent) :
    schedule.indexOf child < schedule.indexOf parent :=
  schedule.index_lt_of_precedes hprecedes

/-- A direct parent bond places its child before its parent. -/
theorem indexOf_lt_of_parent
    (schedule : M.Definition73AtomLinearization)
    {parent child : M.Atom} (hparent : M.Parent parent child) :
    schedule.indexOf child < schedule.indexOf parent :=
  schedule.indexOf_lt_of_precedes (M.precedes_of_parent hparent)

/-- A retained oriented literal bond places its top-side child before its
bottom-side parent. -/
theorem indexOf_lt_of_parentVia
    (schedule : M.Definition73AtomLinearization)
    {edge : M.Edge} {parent child : M.Atom}
    (hvia : M.ParentVia edge parent child) :
    schedule.indexOf child < schedule.indexOf parent :=
  schedule.indexOf_lt_of_parent ⟨edge, hvia⟩

/-- A literal edge shared by a child's Definition 7.3 output support and a
parent's input support respects the schedule.  This is where line-path
well-formedness is needed: it converts the two incidences into the exact
`ParentVia` orientation. -/
theorem indexOf_lt_of_mem_definition73Incoming_outgoing
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {edge : M.Edge} {parent child : M.Atom}
    (hincoming :
      edge ∈ M.definition73IncomingEdgeSupport presentations parent)
    (houtgoing :
      edge ∈ M.definition73OutgoingEdgeSupport presentations child) :
    schedule.indexOf child < schedule.indexOf parent :=
  schedule.indexOf_lt_of_precedes
    (M.precedes_of_mem_definition73Incoming_outgoing hpath presentations
      hincoming houtgoing)

/-- The source-facing top-slot/bottom-port equality supplied by the edge
decomposition also forces the schedule order `child < parent`. -/
theorem indexOf_lt_of_topSlot_eq_bottomPort
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {child parent : M.Atom} {slot : Fin 2} {bottomPort : M.Port}
    (hbottom : bottomPort ∈ M.bottomPortsAt parent)
    (hshared :
      (presentations child).topEdgeAtSlot slot = M.portEdge bottomPort) :
    schedule.indexOf child < schedule.indexOf parent :=
  schedule.indexOf_lt_of_parentVia
    (M.definition73ParentVia_of_topSlot_eq_bottomPort hpath presentations
      hbottom hshared)

end Definition73AtomLinearization

/-! ## Existence from the exact no-return hypothesis -/

/-- The transitive `Precedes` relation is a strict order under the paper's
no-return condition.  It is kept local to the construction so this file does
not install a competing global order instance on nominal atom identities. -/
private theorem ParentAcyclic.definition73PrecedesIsStrictOrder
    (hacyclic : M.ParentAcyclic) : IsStrictOrder M.Atom M.Precedes := by
  letI : Std.Irrefl M.Precedes := ⟨hacyclic.precedes_irrefl⟩
  letI : IsTrans M.Atom M.Precedes :=
    ⟨fun _ _ _ first second => Precedes.trans M first second⟩
  exact {}

/-- Acyclicity produces an explicit finite atom schedule.  The construction
uses a proved linear extension of the strict parent order and then the
increasing enumeration of that finite linear order; it does not postulate a
decidable topological-sort oracle. -/
noncomputable def ParentAcyclic.definition73AtomLinearization
    (hacyclic : M.ParentAcyclic) : M.Definition73AtomLinearization := by
  letI : IsStrictOrder M.Atom M.Precedes :=
    hacyclic.definition73PrecedesIsStrictOrder
  letI : PartialOrder M.Atom := partialOrderOfSO M.Precedes
  letI : Fintype (LinearExtension M.Atom) :=
    Fintype.ofEquiv M.Atom (Equiv.refl M.Atom)
  let ordered : Fin M.atomCount ≃o LinearExtension M.Atom :=
    Fintype.orderIsoFinOfCardEq (LinearExtension M.Atom) (by
      calc
        Fintype.card (LinearExtension M.Atom) = Fintype.card M.Atom :=
          Fintype.card_congr
            (show LinearExtension M.Atom ≃ M.Atom from Equiv.refl M.Atom)
        _ = M.atomCount := Identity.card)
  let atomAt : Fin M.atomCount ≃ M.Atom := ordered.toEquiv
  refine ⟨atomAt, ?_⟩
  intro child parent hprecedes
  change ordered.symm child < ordered.symm parent
  apply ordered.symm.strictMono
  have hstrict :
      StrictMono (toLinearExtension (α := M.Atom)) :=
    (toLinearExtension (α := M.Atom)).monotone.strictMono_of_injective
      (fun _ _ heq => heq)
  exact hstrict hprecedes

/-- The explicit equivalence underlying the fixed noncomputably chosen
acyclic schedule. -/
noncomputable def ParentAcyclic.definition73AtomSchedule
    (hacyclic : M.ParentAcyclic) : Fin M.atomCount ≃ M.Atom :=
  hacyclic.definition73AtomLinearization.atomAt

/-- The fixed noncomputably chosen index of an atom in the acyclic schedule. -/
noncomputable def ParentAcyclic.definition73AtomIndex
    (hacyclic : M.ParentAcyclic) (atom : M.Atom) : Fin M.atomCount :=
  hacyclic.definition73AtomSchedule.symm atom

@[simp]
theorem ParentAcyclic.definition73AtomSchedule_atomIndex
    (hacyclic : M.ParentAcyclic) (atom : M.Atom) :
    hacyclic.definition73AtomSchedule
        (hacyclic.definition73AtomIndex atom) = atom :=
  hacyclic.definition73AtomSchedule.apply_symm_apply atom

@[simp]
theorem ParentAcyclic.definition73AtomIndex_atomSchedule
    (hacyclic : M.ParentAcyclic) (index : Fin M.atomCount) :
    hacyclic.definition73AtomIndex
        (hacyclic.definition73AtomSchedule index) = index :=
  hacyclic.definition73AtomSchedule.symm_apply_apply index

/-- The chosen schedule places every proper descendant before its
ancestor. -/
theorem ParentAcyclic.definition73AtomIndex_lt_of_precedes
    (hacyclic : M.ParentAcyclic) {child parent : M.Atom}
    (hprecedes : M.Precedes child parent) :
    hacyclic.definition73AtomIndex child <
      hacyclic.definition73AtomIndex parent :=
  hacyclic.definition73AtomLinearization.indexOf_lt_of_precedes hprecedes

/-- Chosen-index form of the literal `ParentVia` schedule law. -/
theorem ParentAcyclic.definition73AtomIndex_lt_of_parentVia
    (hacyclic : M.ParentAcyclic)
    {edge : M.Edge} {parent child : M.Atom}
    (hvia : M.ParentVia edge parent child) :
    hacyclic.definition73AtomIndex child <
      hacyclic.definition73AtomIndex parent :=
  hacyclic.definition73AtomLinearization.indexOf_lt_of_parentVia hvia

/-- Chosen-index form for a Definition 7.3 shared output/input edge. -/
theorem ParentAcyclic.definition73AtomIndex_lt_of_mem_incoming_outgoing
    (hacyclic : M.ParentAcyclic)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {edge : M.Edge} {parent child : M.Atom}
    (hincoming :
      edge ∈ M.definition73IncomingEdgeSupport presentations parent)
    (houtgoing :
      edge ∈ M.definition73OutgoingEdgeSupport presentations child) :
    hacyclic.definition73AtomIndex child <
      hacyclic.definition73AtomIndex parent :=
  hacyclic.definition73AtomLinearization
    |>.indexOf_lt_of_mem_definition73Incoming_outgoing hpath presentations
      hincoming houtgoing

end RawIncidence

end

end Boltzmann.Molecule
