module

public import Boltzmann.Molecule.Cutting.Prop133IsolatedUpperRemainder

/-!
# The same cleanup survivor state preserves canonical UD and upper cost

Restrict the original labels to the actual surviving state. Exact survivor
port forms give exact degrees, canonical fixed-end conditions and no degree
two. If the entire original upper carrier survives, its full-component
counter is unchanged. These are the laws supplied by actual Option 1 cleanup.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The original upper/lower labels restricted to one actual survivor state. -/
noncomputable def proposition1217UD.retain (U : M.proposition1217UD)
    (S : Finset M.Atom) (inside : S ⊆ U.state) : M.proposition1217UD := by
  classical
  exact {
    state := S
    upper := U.upper ∩ S
    lower := U.lower ∩ S
    union_eq := by rw [← Finset.union_inter_distrib_right, U.union_eq, Finset.inter_eq_right.mpr inside]
    disjoint_parts := U.disjoint_parts.mono Finset.inter_subset_left Finset.inter_subset_left }

/-- Exact survivor port forms imply exact current degrees at surviving atoms. -/
theorem p1218_survivor_degree {S T : Finset M.Atom}
    (forms : ∀ p : M.Port, M.portAtom p ∈ T → M.portForm T p = M.portForm S p)
    {a : M.Atom} (alive : a ∈ T) : M.degreeIn T a = M.degreeIn S a := by
  classical
  have ports : M.nonFixedPortsIn T a = M.nonFixedPortsIn S a := by
    ext p
    rw [M.mem_nonFixedPortsIn, M.mem_nonFixedPortsIn]
    by_cases owner : M.portAtom p = a
    · rw [forms p (owner.symm ▸ alive)]
    · simp only [owner, false_and]
  exact congrArg Finset.card ports

/-- A survivor restriction with the same port forms retains the complete
original canonical UD geometry, including both C-fixed-end conditions. -/
theorem p1218_survivor_partition_canonical
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (S : Finset M.Atom) (inside : S ⊆ U.state)
    (forms : ∀ p : M.Port, M.portAtom p ∈ S → M.portForm S p = M.portForm U.state p) :
    M.proposition1217IsCanonicalUD hbond (U.retain S inside) := by
  refine ⟨⟨M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left canonical.1.1,
    M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left canonical.1.2.1,
    ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a member
    obtain ⟨upper, remaining⟩ := Finset.mem_inter.mp member
    change M.degreeIn S a ≠ 2
    rw [p1218_survivor_degree forms remaining]
    exact canonical.1.2.2.1 a upper
  · intro a member
    obtain ⟨lower, remaining⟩ := Finset.mem_inter.mp member
    change M.degreeIn S a ≠ 2
    rw [p1218_survivor_degree forms remaining]
    exact canonical.1.2.2.2.1 a lower
  · intro a lower b upper
    exact canonical.1.2.2.2.2 a (Finset.mem_inter.mp lower).1 b (Finset.mem_inter.mp upper).1
  · intro p member kind side fixed
    obtain ⟨upper, remaining⟩ := Finset.mem_inter.mp member
    change M.portForm S p = .nonemptyEnd .fixed at fixed
    rw [forms p remaining] at fixed
    exact canonical.2.1 p upper kind side fixed
  · intro p member kind side fixed
    obtain ⟨lower, remaining⟩ := Finset.mem_inter.mp member
    change M.portForm S p = .nonemptyEnd .fixed at fixed
    rw [forms p remaining] at fixed
    exact canonical.2.2 p lower kind side fixed

/-- Keeping the entire original upper carrier and survivor port forms
preserves its original full-component counter exactly. -/
theorem p1218_survivor_full_upper_eq
    (U : M.proposition1217UD) (S : Finset M.Atom) (inside : S ⊆ U.state)
    (keep : U.upper ⊆ S)
    (forms : ∀ p : M.Port, M.portAtom p ∈ S → M.portForm S p = M.portForm U.state p) :
    M.proposition1217FullComponentNumber (U.retain S inside) = M.proposition1217FullComponentNumber U := by
  classical
  change Nat.card {c : M.BondComponent (U.upper ∩ S) //
    ∀ a ∈ M.componentOfClass (U.upper ∩ S) c, M.degreeIn S a = 4} = _
  rw [Finset.inter_eq_left.mpr keep]
  have predicates : (fun c : M.BondComponent U.upper =>
      ∀ a ∈ M.componentOfClass U.upper c, M.degreeIn S a = 4) =
      (fun c : M.BondComponent U.upper =>
        ∀ a ∈ M.componentOfClass U.upper c, M.degreeIn U.state a = 4) := by
    funext c
    apply propext
    apply forall_congr'
    intro a
    apply forall_congr'
    intro member
    rw [p1218_survivor_degree forms (keep (M.componentOfClass_subset U.upper c member))]
  rw [predicates]
  rfl

end Boltzmann.Molecule.RawIncidence
