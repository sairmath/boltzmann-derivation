module

public import Boltzmann.Molecule.Cutting.EntryExit

/-!
# An original component connection supplies a vertex-simple bond walk

This is the bounded graph step for the ordinary partner case of Proposition
12.15(3c), printed p.149. Extract a path in the existing induced simple graph,
then give every step an actual original bond identity. The original carrier
and both supplied endpoints are unchanged. Parallel bonds are not identified
in the resulting bond walk, and no uniqueness of a bond between atoms is used.

This does not assert that reducing an arbitrary entry/exit walk preserves its
visit to thin-D. The original endpoint separation must still force that visit
for the newly selected path. Outside endpoint selection, original S2/Y
alignment, the indexed attached crossing pair, and the cycle/stem case remain
separate consumers and source obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem c2590_lift_graphWalk
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom}
    {x y : M.AtomIn A} (walk : (M.bondSimpleGraph A).Walk x y) :
    ∃ steps : List (M.BondEdge × M.Atom),
      M.eeIsBondWalk hbond x.1 steps ∧
      x.1 :: steps.map Prod.snd = walk.support.map Subtype.val ∧
      M.eeAtomAt x.1 steps steps.length = y.1 := by
  induction walk with
  | nil => exact ⟨[], trivial, rfl, rfl⟩
  | @cons first next _last adjacent tail ih =>
      obtain ⟨steps, hwalk, hsupport, hlast⟩ := ih
      obtain ⟨bond, hjoin⟩ := ee_exists_joins hbond
        ((M.bondSimpleGraph_adj A first next).mp adjacent).2
      refine ⟨(bond, next.1) :: steps, ⟨hjoin, hwalk⟩, ?_, ?_⟩
      · change first.1 :: (next.1 :: steps.map Prod.snd) =
          first.1 :: tail.support.map Subtype.val
        exact congrArg (List.cons first.1) hsupport
      · simpa only [List.length_cons, ee_atomAt_cons_succ] using hlast

/-- Original connectivity inside the SAME carrier supplies a bond walk
between the SAME supplied endpoints whose atom list has no repetitions.
Every step carries an actual original `BondEdge`; no forest, regularity,
parallel-bond exclusion, or target walk is supplied. -/
theorem ee_reachable_nodup_walk_within
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom}
    {x y : M.AtomIn A} (hsame : M.SameBondComponentWithin A x y) :
    ∃ steps : List (M.BondEdge × M.Atom),
      M.eeIsBondWalk hbond x.1 steps ∧
      (∀ atom ∈ x.1 :: steps.map Prod.snd, atom ∈ A) ∧
      M.eeAtomAt x.1 steps steps.length = y.1 ∧
      (x.1 :: steps.map Prod.snd).Nodup := by
  classical
  obtain ⟨walk, hpath⟩ :=
    ((M.bondSimpleGraph_reachable_iff A x y).mpr hsame).exists_isPath
  obtain ⟨steps, hwalk, hsupport, hlast⟩ := c2590_lift_graphWalk hbond walk
  refine ⟨steps, hwalk, ?_, hlast, ?_⟩
  · intro atom hatom
    rw [hsupport] at hatom
    obtain ⟨vertex, _, hvertex⟩ := List.mem_map.mp hatom
    exact hvertex ▸ vertex.2
  · rw [hsupport]
    exact List.Nodup.map Subtype.val_injective hpath.support_nodup

end Boltzmann.Molecule.RawIncidence
