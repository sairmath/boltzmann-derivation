module

public import Boltzmann.Estimates.Prop97ActualWordFreeSparseGoodReflection

/-!
# The certified small-root Output (DRAFT for co-signature with GAIN)

Locked arXiv:2408.07818v3, Proposition 9.7 (printed pp. 84-85) with the
separation (9.23) that Proposition 9.3(2) needs at every `{33B}` leaf.

The small-root producer of Section 12 returns the existing qualified
`Output` together with, for every final leaf, the actual source of its
`{33B}` pieces. GAIN then transports that source to the final word's own
restriction (states, `ε`, every edge velocity, every atom clock) and so
derives `LowerNoWeakExport certificate.output`. The source witness carries,
in the order of GAIN's requirements (2026-10-03):

1. the actually executed native result: the free set, the native program and
   the branch run on the free output (tally, selected code, refiner and
   profile are the program's literal stages), together with the final tree
   branch's cells and cut list expressed through that native branch;
2. the target: the native result is built on the final leaf's own target
   `word.target leaf.1`, so the target equality is definitional;
3. every `{33B}` piece of the final leaf is the image, at the same index, of
   a native output component under `outputAtomEmbedding`;
4. the final leaf's restriction, read by the literal output-state reader, is
   the native output's restriction;
5. the reader is the literal `q1217ActualOutputState` of the free set;

and, from the selected branch theorem itself (never a new premise), the
native lower no-weak certificate on the native output's restriction.

A leaf without `{33B}` pieces instead carries that fact.

## Nonclaims

This file only fixes types. No `CertifiedOutput` is produced, no branch is
selected and `LowerNoWeakExport` is neither assumed nor derived here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- The free output of a free set of the final leaf's own target. -/
abbrev c12FreeOutput (word : Word source d) (leaf : Leaf word)
    (freeSet : Finset (word.target leaf.1).incidence.Atom) : MoleculeData :=
  generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed freeSet true

/-- **The native source of one final leaf** (GAIN fields 1-5 and the native
lower certificate). -/
structure C12NativeLeafSource (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) where
  /-- Field 1: the free set. -/
  freeSet : Finset (word.target leaf.1).incidence.Atom
  /-- Field 1: the native program actually executed on the free output. -/
  program : OperationTree (c12FreeOutput word leaf freeSet).incidence
    (Definition94Variables d (c12FreeOutput word leaf freeSet).incidence)
  /-- Field 1: the branch of that program run for this final leaf. -/
  native : program.Branch
  /-- Field 1: the native source restriction the program starts from. -/
  start : Set (Definition94Variables d (c12FreeOutput word leaf freeSet).incidence)
  /-- Field 1: the native branch is legal from the optional whole remainder. -/
  legal : native.Legal ⟨CutMolecule.optional
    (CutComponent.remainderOf (c12FreeOutput word leaf freeSet).incidence Finset.univ), start⟩
  /-- Field 1: the final tree branch's cells are the native cells read back. -/
  cells : Branch.cells leaf.2 =
    (q1217ActualOutputState (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        freeSet true d ∘
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        ((word.trace leaf.1).target_isFull input.full)) ⁻¹' Branch.cells native
  /-- Fields 4 and 5: the literal reader maps the final leaf's restriction onto
  the native output's restriction. -/
  restriction :
    q1217ActualOutputState (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        freeSet true d '' (goodnessContext input word leaf).restriction =
      (native.run ⟨CutMolecule.optional
        (CutComponent.remainderOf (c12FreeOutput word leaf freeSet).incidence Finset.univ),
        start⟩).restriction
  /-- Field 3: each `{33B}` piece is the image, at the same index, of a native
  output component. -/
  thirtyThreeB : ∀ (i : ℕ) (X : (word.target leaf.1).incidence.CutComponent),
    (outputMolecule word leaf)[i]? = some X → X.IsThirtyThreeB →
      ∃ Y : (c12FreeOutput word leaf freeSet).incidence.CutComponent,
        (native.run ⟨CutMolecule.optional
          (CutComponent.remainderOf (c12FreeOutput word leaf freeSet).incidence Finset.univ),
          start⟩).molecule[i]? = some Y ∧ Y.IsThirtyThreeB ∧
        X.atoms = Y.atoms.map (outputAtomEmbedding (word.target leaf.1)
          (word.trace leaf.1).target_wellFormed freeSet true)
  /-- The native lower no-weak certificate, from the selected branch theorem:
  every native `{33B}` output component lies in a lower set with no weak
  degeneracy at the splitting datum of every native state. -/
  nativeLower : ∀ (j : ℕ) (Y : (c12FreeOutput word leaf freeSet).incidence.CutComponent),
    (native.run ⟨CutMolecule.optional
      (CutComponent.remainderOf (c12FreeOutput word leaf freeSet).incidence Finset.univ),
      start⟩).molecule[j]? = some Y → Y.IsThirtyThreeB →
    ∀ state ∈ (native.run ⟨CutMolecule.optional
      (CutComponent.remainderOf (c12FreeOutput word leaf freeSet).incidence Finset.univ),
      start⟩).restriction,
      ∃ L : Finset (c12FreeOutput word leaf freeSet).incidence.Atom, Y.atoms ⊆ L ∧
        ∃ D : (c12FreeOutput word leaf freeSet).incidence.SplittingData d,
          D.eps = epsilon ∧ (∀ e, D.v e = (state.1 e).2) ∧ D.t = state.2 ∧
            (c12FreeOutput word leaf freeSet).incidence.definition1216WeakDegeneracyCount D L = 0

/-- **The `{33B}` source of one final leaf**: either it has no `{33B}` piece, or
its pieces come from a native source result. -/
inductive C12LeafThirtyThreeBSource (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) : Type
  | noThirtyThreeB (none : ∀ (i : ℕ) (X : (word.target leaf.1).incidence.CutComponent),
      (outputMolecule word leaf)[i]? = some X → ¬ X.IsThirtyThreeB)
  | native (src : C12NativeLeafSource input word leaf)

/-- **The certified Output**: the literal qualified Output and the source of
the `{33B}` pieces of each of its final leaves. -/
structure CertifiedOutput (constants : Constants)
    (input : QualifiedSourceInput source family d epsilon) where
  /-- The literal existing qualified Output. -/
  output : Output constants input
  /-- The actual `{33B}` source of every final leaf. -/
  thirtyThreeBSource : ∀ leaf : Leaf output.word,
    C12LeafThirtyThreeBSource input output.word leaf

end

end Boltzmann.HardSphere.Proposition97Qualified
