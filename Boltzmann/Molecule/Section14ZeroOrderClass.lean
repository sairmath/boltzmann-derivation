module

public import Boltzmann.Molecule.Section14ZeroOrderIsomorphism
public import Boltzmann.Molecule.Section14ZeroOrderRepresentative

/-!
# The single original zero-order class in the leading source

The exact T representatives retain their original Definition 3.3 quotient
relation. The empty-word representative proves existence; the complete
original isomorphism proves uniqueness. The inclusion into the source T
quotient is injective, so the free term has multiplicity one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- The original zero-order leading representatives. -/
structure Section14ZeroOrderRepresentative (parameters : MoleculeData.Definition320TParameters)
    (M : LabeledMolecule) : Prop where
  exactT : MoleculeData.ExactIsTRepresentative parameters M
  rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0
  atoms : M.data.incidence.atomCount = 0

/-- The original source relation restricted to its zero-order part. -/
abbrev Section14ZeroOrderClass (parameters : MoleculeData.Definition320TParameters) :=
  Quotient (representativeSetoid (Section14ZeroOrderRepresentative parameters))

/-- The unchanged representative gives the inclusion into the original T sum. -/
def section14ZeroOrderClassToExactT (parameters : MoleculeData.Definition320TParameters) :
    Section14ZeroOrderClass parameters → ExactDefinition320T parameters :=
  Quotient.map (fun M => ⟨M.1, M.2.exactT⟩) (fun _ _ related => related)

theorem section14ZeroOrderClassToExactT_injective (parameters : MoleculeData.Definition320TParameters) :
    Function.Injective (section14ZeroOrderClassToExactT parameters) := by
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro source target equal
  have related : LabeledMoleculeEquivalent source.1 target.1 :=
    @Quotient.exact {M : LabeledMolecule // MoleculeData.ExactIsTRepresentative parameters M}
      (representativeSetoid (MoleculeData.ExactIsTRepresentative parameters)) _ _ equal
  exact Quotient.sound related

/-- Every two zero-order source classes are equal by the actual original
isomorphism, with all incidence and root-label fields retained. -/
theorem section14ZeroOrderClass_subsingleton (parameters : MoleculeData.Definition320TParameters) :
    Subsingleton (Section14ZeroOrderClass parameters) := by
  refine ⟨fun first second => Quotient.inductionOn₂ first second ?_⟩
  intro source target
  exact Quotient.sound ⟨section14_zeroOrder_iso source.2.exactT target.2.exactT
    source.2.rhoZero target.2.rhoZero source.2.atoms target.2.atoms⟩

/-- The actual zero-order source has exactly one member below the printed
strict particle cutoff; its witness is the existing empty-word molecule. -/
abbrev section14ZeroOrderClassUnique (parameters : MoleculeData.Definition320TParameters)
    (particleCap : 1 < parameters.clusterCap) : Unique (Section14ZeroOrderClass parameters) := by
  letI := section14ZeroOrderClass_subsingleton parameters
  exact
    { default := Quotient.mk _ ⟨section15RootSpectators parameters.ell {1},
        ⟨section14_zeroOrder_canonical_T parameters particleCap,
          section14_zeroOrder_canonical_rho parameters.ell, rfl⟩⟩
      uniq := fun _ => Subsingleton.elim _ _ }

end
end Boltzmann.Molecule
