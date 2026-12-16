module

public import Boltzmann.Molecule.LinePath

/-!
# Actual boundary atoms and ancestor order in a line traversal

The last atom is selected by the actual finish/step constructors. The
indexed incoming edge has its recorded bottom incidence, and the indexed
top edge has its recorded top incidence at that selected last atom.
Every listed atom is an ancestor of the starting atom; the selected last
atom is an ancestor of every listed atom. Both relations retain the
original parent bonds and include equality at the appropriate boundary.

No well-formedness, acyclicity, atom or edge nodup, layer data, target
certificate, or endpoint end-form assumption is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

variable {M : RawIncidence} {incoming top : M.Edge} {start : M.Atom}

/-- The actual final atom at which the traversal's finish constructor is recorded. -/
@[simp] noncomputable def lastAtom {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom} :
    M.LineTraversal incoming start top → M.Atom
  | @LineTraversal.finish _ _ _ atom _ => atom
  | .step _ _ rest => lastAtom rest

/-- The selected final atom is a member of the actual recorded atom list. -/
theorem lastAtom_mem_atoms (walk : M.LineTraversal incoming start top) :
    walk.lastAtom ∈ walk.atoms := by
  induction walk with
  | finish => simp
  | step serial parentVia rest ih => simp [ih]

/-- The indexed incoming edge has the recorded bottom-side incidence at the start. -/
theorem edgeAtAtomOnSide_incoming (walk : M.LineTraversal incoming start top) :
    M.EdgeAtAtomOnSide start .bottom incoming := by
  cases walk with
  | finish serial => exact serial.1
  | step serial parentVia rest => exact serial.1

/-- The indexed top edge has its actual top-side incidence at the selected final atom. -/
theorem edgeAtAtomOnSide_top_lastAtom (walk : M.LineTraversal incoming start top) :
    M.EdgeAtAtomOnSide walk.lastAtom .top top := by
  induction walk with
  | finish serial => exact serial.2.1
  | step serial parentVia rest ih => exact ih

/-- Every recorded atom is an ancestor of the indexed starting atom,
using the original parent-to-child bonds and reflexivity at the start. -/
theorem isAncestor_start_of_mem_atoms (walk : M.LineTraversal incoming start top)
    {atom : M.Atom} (member : atom ∈ walk.atoms) : M.IsAncestor atom start := by
  induction walk generalizing atom with
  | @finish incoming top start serial =>
      simp only [atoms, List.mem_singleton] at member
      subst atom
      exact M.isAncestor_refl start
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [atoms, List.mem_cons] at member
      rcases member with rfl | member
      · exact M.isAncestor_refl _
      · exact RawIncidence.IsAncestor.trans M (ih member)
          (M.isAncestor_of_parent ⟨bond, parentVia⟩)

/-- The actual final atom is an ancestor of every recorded atom, following
the remaining original parent bonds and allowing the final atom itself. -/
theorem lastAtom_isAncestor_of_mem_atoms (walk : M.LineTraversal incoming start top)
    {atom : M.Atom} (member : atom ∈ walk.atoms) :
    M.IsAncestor walk.lastAtom atom := by
  induction walk generalizing atom with
  | @finish incoming top start serial =>
      simp only [atoms, List.mem_singleton] at member
      subst atom
      exact M.isAncestor_refl start
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [atoms, List.mem_cons] at member
      rcases member with rfl | member
      · exact RawIncidence.IsAncestor.trans M (ih rest.current_mem_atoms)
          (M.isAncestor_of_parent ⟨bond, parentVia⟩)
      · exact ih member

end Boltzmann.Molecule.RawIncidence.LineTraversal
