module

public import Boltzmann.Molecule.AllLineAtomPrefixClockAndDomain

/-!
# The actual strict-past atom tuple before a first repeated event time

Locked source: arXiv:2408.07818v3, Definition 7.3(3), equation (7.5),
and Remark 7.4, printed pages 64--65. The whole original time domain
does not impose a total order or injectivity on unrelated atom times.
For the finite ACTUAL atom carrier, a noninjective real tuple nevertheless
has a first repeated time, and its strict-past restriction is injective.
The original tuple itself remains noninjective.

The actual all-line prefix state's time reader needs only injectivity ON
its retained original atoms, not on deleted or later atoms. No arbitrary
numbering, replacement time tuple, target clock agreement or total sector
is supplied. These finite structural results do not prove that ties have
zero singular-measure mass, regularity of any contact, descendant closure,
a prefix reduction or prescribed dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set

noncomputable section

/-- A finite actual atom tuple with a repeated time has a earliest repeated
time; strictly earlier original atoms still have distinct literal times. -/
theorem exists_definition73FirstRepeatedAtomTime
    {M : RawIncidence} (times : Definition73RealAtomTimes M)
    (notInjective : ¬ Function.Injective times) :
    ∃ first second : M.Atom, first ≠ second ∧ times first = times second ∧
      Set.InjOn times {atom | times atom < times first} := by
  have repeated : ∃ first second : M.Atom,
      first ≠ second ∧ times first = times second := by
    by_contra none
    apply notInjective
    intro first second equal
    by_contra different
    exact none ⟨first, second, different, equal⟩
  let tied : Finset M.Atom := Finset.univ.filter
    (fun atom ↦ ∃ other, atom ≠ other ∧ times atom = times other)
  have tiedNonempty : tied.Nonempty := by
    obtain ⟨first, second, different, equal⟩ := repeated
    exact ⟨first, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, second, different, equal⟩⟩
  obtain ⟨first, firstMember, earliest⟩ := tied.exists_min_image times tiedNonempty
  obtain ⟨second, different, equal⟩ := (Finset.mem_filter.mp firstMember).2
  refine ⟨first, second, different, equal, ?_⟩
  intro lower lowerBefore other _ sameTime
  by_contra distinct
  have lowerMember : lower ∈ tied := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, other, distinct, sameTime⟩
  exact (not_le_of_gt lowerBefore) (earliest lower lowerMember)

namespace MoleculeData

/-- Restricting to the actual selected atom carrier needs injectivity only
there. Later or omitted events may have genuinely repeated times. -/
theorem allLineAtomPrefixRealAssociatedState_time_injective_of_injOn
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hinjective : Set.InjOn state.2 (selected : Set data.incidence.Atom)) :
    Function.Injective (data.allLineAtomPrefixRealAssociatedState hWF selected state).2 := by
  intro first second equal
  apply (data.allLineAtomPrefixAtomEquivIdentity selected).symm.injective
  apply Subtype.ext
  exact hinjective ((data.allLineAtomPrefixAtomEquivIdentity selected).symm first).2
    ((data.allLineAtomPrefixAtomEquivIdentity selected).symm second).2 equal

end MoleculeData

end

end Boltzmann.Molecule
