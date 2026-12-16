module

public import Boltzmann.HardSphere.Section5FullRegularRetainedCoverage
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootActualErrorFiniteClassFirst

/-!
# The original full error retained carrier is finite

Reuse the established Definition-5.11 error-class finiteness and the exact
physical tail-placement equivalence. No new raw-carrier count, creation
coverage, or later-chapter estimate is required.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}

/-- The original full error retained quotient, without an actual-image condition. -/
abbrev FullErrorRetainedClass :=
  {retained : Definition510Equation517PhysicalRetainedClass N ell s parameters //
    Definition510Equation517PhysicalRetainedClassIsError retained ∧ retainedClassIsFull retained}

/-- Existing finite error classes and literal physical placements cover
the entire original error retained quotient at fixed ambient labels. -/
theorem physicalErrorRetainedClass_finite (s_le_N : s ≤ N) :
    Finite (Definition510Equation517PhysicalErrorRetainedClass N ell s parameters) := by
  letI := definition537PhysicalActualErrorRetainedTailIndex_finite (N - s) ell s parameters
  have finite : Finite (Definition510Equation517PhysicalErrorRetainedClass (s + (N - s)) ell s parameters) :=
    Finite.of_equiv _ (definition537PhysicalActualErrorRetainedTailEquiv (N - s) ell s parameters).symm
  simpa only [Nat.add_sub_of_le s_le_N] using finite

/-- Fullness restricts the already finite original error quotient. -/
theorem fullErrorRetainedClass_finite (s_le_N : s ≤ N) :
    Finite (FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) := by
  letI := physicalErrorRetainedClass_finite (ell := ell) (parameters := parameters) s_le_N
  let forget (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
      Definition510Equation517PhysicalErrorRetainedClass N ell s parameters := ⟨retained.1, retained.2.1⟩
  exact Finite.of_injective forget (fun _ _ same => Subtype.ext
    (congrArg (fun retained : Definition510Equation517PhysicalErrorRetainedClass N ell s parameters => retained.1) same))

/-- Read one original physical representative of an arbitrary full error class. -/
def fullErrorRetainedRepresentative
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    Definition510Equation517PhysicalRetainedRepresentative N ell s parameters := Quotient.out retained.1

/-- The representative is in the same original physical quotient class. -/
theorem fullErrorRetainedRepresentative_class
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    definition510Equation517PhysicalRetainedClass (fullErrorRetainedRepresentative retained) = retained.1 :=
  Quotient.out_eq retained.1

/-- Both the literal error predicate and full ends survive representative choice. -/
theorem fullErrorRetainedRepresentative_conditions
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    Definition57PhysicalExactIsFErrorRepresentative parameters ell s (fullErrorRetainedRepresentative retained).1 ∧
      (fullErrorRetainedRepresentative retained).1.data.IsFull := by
  have conditions := retained.2
  rw [← fullErrorRetainedRepresentative_class retained] at conditions
  exact conditions

/-- The representative in the original positive single-layer carrier. -/
def fullErrorRetainedOneLayer
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    Definition57OneLayerMolecule ell :=
  let conditions := (fullErrorRetainedRepresentative_conditions retained).1.1.1
  ⟨(fullErrorRetainedRepresentative retained).1, conditions.1, conditions.2.1.1, conditions.2.1.2⟩

/-- Its original physical labels stay in the fixed ambient interval. -/
theorem fullErrorRetained_labelBounds
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (line : (fullErrorRetainedOneLayer retained).molecule.data.incidence.Line) :
    (fullErrorRetainedOneLayer retained).molecule.labels line ∈ Finset.Icc 1 N :=
  (fullErrorRetainedRepresentative retained).2.2
    (((fullErrorRetainedRepresentative retained).1.labels.mem_labelSet _).mpr ⟨line, rfl⟩)

/-- The proper full error molecule has an actual complete O-deletion. -/
def fullErrorRetainedDeletion
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    AllODeletedCMolecule (fullErrorRetainedOneLayer retained).molecule.data :=
  Classical.choice (allODeletedCMolecule_nonempty_of_isFull _
    (fullErrorRetainedOneLayer retained).molecule.wellFormed
    (fullErrorRetainedRepresentative_conditions retained).2)

/-- Its own forest supplies the original paper's full O-atom indexing. -/
theorem fullErrorRetainedIndex
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    Definition57ExactPaperOAtomIndexing (fullErrorRetainedOneLayer retained) :=
  definition57ExactPaperOAtomIndexing_of_forest (fullErrorRetainedOneLayer retained)
    (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.2.2.2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
