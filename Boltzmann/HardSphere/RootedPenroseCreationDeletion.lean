module

public import Boltzmann.HardSphere.RootedPenroseCreationTrace
public import Boltzmann.Molecule.Governing

/-!
# Reverse all-O deletion for Proposition 5.10 creation traces

Every certified O-creation is definitionally a certified O-deletion in the
reverse direction.  This file composes those reverse certificates for a
finite labeled creation chain.  A chain from `start` to `target` therefore
gives an `AllODeletion` from `target.data` back to `start.data` whenever the
start is a C-molecule.  The last creation is deleted first, exactly as
required by the dependent endpoints of `AllODeletion.step`.

The generic construction does not assert that an arbitrary chain starts at a
C-molecule.  The Proposition-5.10 specialization supplies this fact from its
fixed base C-molecule and hence yields an actual `AllODeletedCMolecule` whose
terminal carrier is the base molecule.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace AllODeletion

/-! ## Exact carrier of deleted O-atoms -/

/-- The atoms deleted by an all-O deletion, expressed in the original source
atom carrier.  At a step, atoms deleted later are transported back through
the inverse of the retained-atom equivalence before the current site is
inserted. -/
noncomputable def deletedAtoms {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    Finset source.incidence.Atom :=
  match deletion with
  | .done _ _ _ => ∅
  | .step first rest => by
      classical
      exact insert first.site.atom
        (rest.deletedAtoms.image fun atom =>
          (first.atomEquiv.symm atom).1)

@[simp]
theorem deletedAtoms_done (data : MoleculeData) (wellFormed : data.WellFormed)
    (isCMolecule : data.IsCMolecule) :
    (AllODeletion.done data wellFormed isCMolecule).deletedAtoms = ∅ :=
  rfl

@[simp]
theorem deletedAtoms_step {source middle target : MoleculeData}
    (first : ODeletion source middle)
    (rest : AllODeletion middle target) :
    (AllODeletion.step first rest).deletedAtoms =
      insert first.site.atom
        (rest.deletedAtoms.image fun atom =>
          (first.atomEquiv.symm atom).1) :=
  rfl

/-- The source O-atoms are exactly the sites removed by the deletion
sequence.  In particular, this records both coverage and exclusivity: every
source O-atom is deleted, and no C-atom is listed as a deletion site. -/
theorem atomKind_eq_O_iff_mem_deletedAtoms
    {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (atom : source.incidence.Atom) :
    source.incidence.atomKind atom = .O ↔
      atom ∈ deletion.deletedAtoms := by
  induction deletion with
  | done data _ isCMolecule =>
      simp [deletedAtoms, isCMolecule atom]
  | @step source middle target first rest ih =>
      rw [OCreation.atomKind_eq_O_iff_inserted_or_retained first atom]
      simp only [deletedAtoms_step, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (hsite | ⟨middleAtom, hO, hatom⟩)
        · exact Or.inl hsite
        · refine Or.inr ⟨middleAtom, (ih middleAtom).mp hO, ?_⟩
          exact hatom.symm
      · rintro (hsite | ⟨middleAtom, hmem, hatom⟩)
        · exact Or.inl hsite
        · exact Or.inr ⟨middleAtom, (ih middleAtom).mpr hmem,
            hatom.symm⟩

/-- Finset form of exact deletion-site coverage. -/
theorem overlapAtoms_eq_deletedAtoms
    {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.incidence.overlapAtoms = deletion.deletedAtoms := by
  ext atom
  rw [source.incidence.mem_overlapAtoms]
  exact deletion.atomKind_eq_O_iff_mem_deletedAtoms atom

/-- An all-O deletion has one recorded deletion site for each source
O-atom. -/
theorem card_deletedAtoms_eq_overlapAtomNumber
    {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    deletion.deletedAtoms.card = source.incidence.overlapAtomNumber := by
  rw [RawIncidence.overlapAtomNumber,
    deletion.overlapAtoms_eq_deletedAtoms]

end AllODeletion

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace LabeledOCreationChain

/-! ## Reversing a labeled creation chain -/

/-- Compose the reverse deletion certificates of a labeled creation chain.
The C-molecule hypothesis belongs only to the terminal `done` constructor;
well-formedness is already part of the initial `LabeledMolecule`. -/
def toAllODeletion {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (start_isCMolecule : start.data.IsCMolecule) :
    AllODeletion target.data start.data :=
  match chain with
  | .nil => .done start.data start.wellFormed start_isCMolecule
  | .snoc prior created =>
      .step created.creation (prior.toAllODeletion start_isCMolecule)

@[simp]
theorem toAllODeletion_nil {start : LabeledMolecule}
    (start_isCMolecule : start.data.IsCMolecule) :
    (LabeledOCreationChain.nil
      (start := start)).toAllODeletion start_isCMolecule =
      .done start.data start.wellFormed start_isCMolecule :=
  rfl

@[simp]
theorem toAllODeletion_snoc
    {start current target : LabeledMolecule}
    (prior : LabeledOCreationChain start current)
    (created : LabeledOCreation current target)
    (start_isCMolecule : start.data.IsCMolecule) :
    (prior.snoc created).toAllODeletion start_isCMolecule =
      .step created.creation (prior.toAllODeletion start_isCMolecule) :=
  rfl

/-- The cumulative particle-line equivalence of the reverse deletion is
exactly the cumulative final-to-initial equivalence of the creation chain. -/
theorem toAllODeletion_lineEquiv
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (start_isCMolecule : start.data.IsCMolecule) :
    (chain.toAllODeletion start_isCMolecule).lineEquiv =
      chain.lineToStartEquiv := by
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      apply Equiv.ext
      intro line
      change
        (prior.toAllODeletion start_isCMolecule).lineEquiv
            (created.creation.lineEquiv line) =
          prior.lineToStartEquiv (created.creation.lineEquiv line)
      rw [ih]

/-- Pointwise form of the exact particle-line compatibility. -/
@[simp]
theorem toAllODeletion_lineEquiv_apply
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (start_isCMolecule : start.data.IsCMolecule)
    (line : target.data.incidence.Line) :
    (chain.toAllODeletion start_isCMolecule).lineEquiv line =
      chain.lineToStartEquiv line := by
  rw [chain.toAllODeletion_lineEquiv start_isCMolecule]

/-- Exact compatibility of the reverse all-O deletion with the physical
labels carried by the labeled creation chain. -/
theorem label_allODeletion_lineEquiv
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (start_isCMolecule : start.data.IsCMolecule)
    (line : target.data.incidence.Line) :
    target.labels line =
      start.labels
        ((chain.toAllODeletion start_isCMolecule).lineEquiv line) := by
  rw [chain.toAllODeletion_lineEquiv_apply start_isCMolecule]
  exact chain.label_lineToStartEquiv line

/-- The reverse deletion sites, transported to the final atom carrier, are
exactly the atoms introduced by the creation chain. -/
theorem toAllODeletion_deletedAtoms
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (start_isCMolecule : start.data.IsCMolecule) :
    (chain.toAllODeletion start_isCMolecule).deletedAtoms =
      chain.insertedAtoms := by
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      simp only [toAllODeletion_snoc, AllODeletion.deletedAtoms_step,
        insertedAtoms_snoc]
      rw [ih]

/-- Package the reverse chain as an all-O-deleted C-molecule result.  This
construction is available only when the chain's start is supplied as a
C-molecule. -/
def toAllODeletedCMolecule
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (start_isCMolecule : start.data.IsCMolecule) :
    AllODeletedCMolecule target.data where
  target := start.data
  deletion := chain.toAllODeletion start_isCMolecule

@[simp]
theorem toAllODeletedCMolecule_target
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (start_isCMolecule : start.data.IsCMolecule) :
    (chain.toAllODeletedCMolecule start_isCMolecule).target = start.data :=
  rfl

end LabeledOCreationChain

namespace Definition510CreationTrace

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-! ## Proposition-5.10 specialization -/

/-- Deleting the trace-created O-atoms in reverse chronological order returns
the exact fixed base C-molecule. -/
def allODeletion
    (trace : Definition510CreationTrace base G schedule target) :
    AllODeletion target.data base.1.data :=
  trace.chain.toAllODeletion base.1.isCMolecule

/-- The exact relational all-O-deleted C-molecule realization supplied by a
Proposition-5.10 creation trace. -/
def allODeletedCMolecule
    (trace : Definition510CreationTrace base G schedule target) :
    AllODeletedCMolecule target.data where
  target := base.1.data
  deletion := trace.allODeletion

@[simp]
theorem allODeletedCMolecule_target
    (trace : Definition510CreationTrace base G schedule target) :
    trace.allODeletedCMolecule.target = base.1.data :=
  rfl

/-- The trace reverse deletion uses the same cumulative particle-line map as
the creation-chain ancestry map. -/
theorem allODeletion_lineEquiv
    (trace : Definition510CreationTrace base G schedule target) :
    trace.allODeletion.lineEquiv = trace.chain.lineToStartEquiv :=
  trace.chain.toAllODeletion_lineEquiv base.1.isCMolecule

/-- Physical labels are preserved by the exact reverse deletion back to the
canonical base labeling. -/
theorem label_allODeletion_lineEquiv
    (trace : Definition510CreationTrace base G schedule target)
    (line : target.data.incidence.Line) :
    target.labels line =
      definition510BaseLineLabeling base
        (trace.allODeletion.lineEquiv line) := by
  exact trace.chain.label_allODeletion_lineEquiv
    base.1.isCMolecule line

/-- The deletion sites of the trace-specialized all-O deletion are exactly
the final target O-atoms.  This is the carrier-exact coverage needed when the
target is later restricted to retained components. -/
theorem overlapAtoms_eq_allODeletion_deletedAtoms
    (trace : Definition510CreationTrace base G schedule target) :
    target.data.incidence.overlapAtoms =
      trace.allODeletion.deletedAtoms :=
  trace.allODeletion.overlapAtoms_eq_deletedAtoms

/-- Pointwise form of exact O-atom coverage by the reverse deletion. -/
theorem target_atomKind_eq_O_iff_mem_allODeletion_deletedAtoms
    (trace : Definition510CreationTrace base G schedule target)
    (atom : target.data.incidence.Atom) :
    target.data.incidence.atomKind atom = .O ↔
      atom ∈ trace.allODeletion.deletedAtoms :=
  trace.allODeletion.atomKind_eq_O_iff_mem_deletedAtoms atom

/-- The reverse deletion sites also agree with the independently defined
final-carrier set of atoms introduced by the trace. -/
theorem allODeletion_deletedAtoms_eq_insertedAtoms
    (trace : Definition510CreationTrace base G schedule target) :
    trace.allODeletion.deletedAtoms = trace.insertedAtoms :=
  trace.chain.toAllODeletion_deletedAtoms base.1.isCMolecule

end Definition510CreationTrace

end

end Boltzmann.HardSphere
