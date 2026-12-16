module

public import Boltzmann.Molecule.InitialGainDecoration
public import Boltzmann.Molecule.ExactDefinition320

/-!
# Corrected bottom support for initial-gain sources

Only the bottom support alternative in Definition 3.20(1d) changes. The
physical molecule, pure-edge forest clause, layer caps and all upper-layer
conditions are the existing ones. Empty gain sets recover the old predicate.
The predicates below are used by the corrected Section 5 source construction;
they do not assert that an arbitrary decorated molecule is a regular source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section
namespace InitialGainSet

variable {data : MoleculeData}

def Definition320ClauseDBottom (gain : InitialGainSet data)
    (wellFormed : data.WellFormed) : Prop :=
  ∀ line ∈ data.layers.linesCrossingAt data.layers.bounds.bottom,
    data.ConnectedToAnotherCrossingLine data.layers.bounds.bottom line ∨
      (∃ supported : data.incidence.Line,
        gain.LineHasInitialSupport wellFormed supported ∧
          data.incidence.LinesConnectedVia
            (data.layers.atomsAt data.layers.bounds.bottom) line supported) ∨
      gain.LineHasInitialSupport wellFormed line

def Definition320ClauseDAt (gain : InitialGainSet data)
    (wellFormed : data.WellFormed) (layer : AtomLayer data.layers.bounds) : Prop :=
  if layer = data.layers.bounds.bottom then gain.Definition320ClauseDBottom wellFormed
  else ∃ previous : AtomLayer data.layers.bounds, data.Definition320ClauseDAbove layer previous

@[simp] theorem empty_clauseDBottom (wellFormed : data.WellFormed) :
    (empty data).Definition320ClauseDBottom wellFormed ↔
      data.Definition320ClauseDBottom wellFormed := by
  simp only [Definition320ClauseDBottom, MoleculeData.Definition320ClauseDBottom,
    empty_lineHasInitialSupport]

@[simp] theorem empty_clauseDAt (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    (empty data).Definition320ClauseDAt wellFormed layer ↔
      data.Definition320ClauseDAt wellFormed layer := by
  unfold Definition320ClauseDAt MoleculeData.Definition320ClauseDAt
  split_ifs <;> simp only [empty_clauseDBottom]

end InitialGainSet

namespace InitialGainMolecule

/-- Embed an existing physical source with no new initial gain. -/
def ofMolecule (M : LabeledMolecule) : InitialGainMolecule := ⟨M, InitialGainSet.empty M.data⟩

/-- Author-corrected actual regular source. The exact component carriers and
all-line lifespan condition are retained; only bottom support is extended. -/
def ExactIsFRepresentative (parameters : MoleculeData.Definition320Parameters)
    (decorated : InitialGainMolecule) : Prop :=
  let M := decorated.molecule
  M.data.layers.bounds.ellLo = 1 ∧
    M.data.layers.bounds.ellHi = parameters.ell ∧
    M.data.layers.AllParticleLinesHaveNonemptyLifespan ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer) ∧
    (∀ layer : AtomLayer M.data.layers.bounds,
      M.data.Definition320ClauseBAt M.wellFormed layer) ∧
    M.data.ExactDefinition320ClauseC M.wellFormed ∧
    ∀ layer : AtomLayer M.data.layers.bounds,
      decorated.gain.Definition320ClauseDAt M.wellFormed layer

@[simp] theorem ofMolecule_exactIsFRepresentative
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule) :
    (ofMolecule M).ExactIsFRepresentative parameters ↔
      MoleculeData.ExactIsFRepresentative parameters M := by
  simp only [ExactIsFRepresentative, ofMolecule, MoleculeData.ExactIsFRepresentative,
    InitialGainSet.empty_clauseDAt]

end InitialGainMolecule
end
end Boltzmann.Molecule
