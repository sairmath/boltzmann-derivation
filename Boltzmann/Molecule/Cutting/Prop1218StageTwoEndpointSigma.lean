module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoConnectedPrefixes
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryCharge
public import Boltzmann.Molecule.Cutting.UpSigma

/-!
# The whole-state sigma endpoint of a connected region

All adjacency and connected prefixes below are measured in the original
state S. A nonempty connected prefix B can be extended by an original
boundary atom m. The source lower forest gives exactly one new fixed port
at m after deleting B, so its degree in S minus B is its original degree
minus one. The general C/O single-erase law then computes the next whole
state's sigma increment.

This is finite-set induction on an endpoint identity, not another cutting
Run. It imposes no elementary shape or canonicality condition on the
auxiliary deletion order. In particular the single-erase law already counts
all surviving atoms, including upper atoms on affected maximal segments;
no lower-only boundary sum is substituted for that whole-state count.

The hypothesis is restricted ov-connectivity in S. No whole maximal segment
is required to lie in the region or lower. The numerical two-mark endpoint
and its application to the original recorded census are separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Deleting a nonempty old-state ov-connected lower region has an exact
whole-state sigma change. The first deletion contributes six minus twice
its old degree; every later boundary deletion contributes eight minus twice
its old degree. -/
theorem p1218_connected_endpoint_sigmaTwo
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y) :
    M.sigmaTwo (U.state \ A) - M.sigmaTwo U.state =
      8 * (A.card : ℤ) - 2 * (∑ a ∈ A, (M.degreeIn U.state a : ℤ)) - 2 := by
  classical
  refine FiniteMarkedSelection.p1218_connected_finset_induction
    (r := M.proposition1218OvAdjacentIn U.state) connected nonempty
    (fun B => M.sigmaTwo (U.state \ B) - M.sigmaTwo U.state =
      8 * (B.card : ℤ) - 2 * (∑ a ∈ B, (M.degreeIn U.state a : ℤ)) - 2) ?_ ?_
  · intro a member
    have current : a ∈ U.state := proposition1217_lower_subset_state U (hA member)
    have law := M.sigmaTwo_erase hpath hacyclic hreg hnoTwo current
    simp only [Finset.sdiff_singleton_eq_erase, Finset.card_singleton,
      Nat.cast_one, Finset.sum_singleton]
    omega
  · intro B subset nonemptyB connectedB b hb m hm edge previous
    obtain ⟨hmA, hmB⟩ := Finset.mem_sdiff.mp hm
    have lower : B ⊆ U.lower := subset.trans hA
    have remaining : m ∈ U.lower \ B := Finset.mem_sdiff.mpr ⟨hA hmA, hmB⟩
    have adjacent : M.proposition1218OvAdjacentIn U.state m b := by
      rcases edge with forward | backward
      · exact M.proposition1218_ovAdjacentIn_symm forward
      · exact backward
    have boundary : m ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B :=
      (p1218_mem_stageTwoOvBoundary U.state U.lower B m).mpr
        ⟨remaining, b, hb, adjacent⟩
    have degree := p1218_boundary_degree_law hpath hacyclic hreg hnoTwo hbond
      forest hno lower nonemptyB connectedB remaining
    rw [ite_eq_left boundary] at degree
    have current : m ∈ U.state \ B := Finset.mem_sdiff.mpr
      ⟨proposition1217_lower_subset_state U (hA hmA), hmB⟩
    have law := M.sigmaTwo_erase hpath hacyclic hreg hnoTwo current
    have remainder : U.state \ insert m B = (U.state \ B).erase m := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    simp only [remainder, Finset.card_insert_of_notMem hmB, Finset.sum_insert hmB,
      Nat.cast_add, Nat.cast_one]
    omega

end Boltzmann.Molecule.RawIncidence
