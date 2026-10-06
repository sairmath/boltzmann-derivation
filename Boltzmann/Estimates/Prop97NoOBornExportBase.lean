module

public import Boltzmann.Estimates.Section92ActualOBornEmptyEnds
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssembly
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ErrorFinaleAssembly

/-!
# The no-O-born trace export of a Proposition 9.7 Output: base

Locked arXiv:2408.07818v3: Definition 8.10 and Definition 3.10(1) (deletions
before cuts; deleting an O-atom), Definition 12.8(1) (the separating deletions of
the layer refining), Proposition 9.7 (printed pp. 84–85).

The Section 9.2 per-leaf consumer integrates the coordinates of the empty ends of
a leaf target first; it needs that no deletion of the word creates an empty end
(`Section92ActualOBornEmptyEnds.NoOBornEmptyEndCore`). This module provides the
trace conjunct carried by the twins of the Proposition 9.7 producers in the
namespace `Proposition97Qualified.NoOBorn`:

* the conjunct `∀ β, (output.word.trace β).SplicesNoEmptyEnd` of a qualified
  and of a normalized-error Output gives `NoOBornEmptyEndCore` of its per-leaf
  core (`noOBornEmptyEndCore_of_traces_output`,
  `noOBornEmptyEndCore_of_traces_normalizedOutput`);
* the two leaf-wise word assemblies keep the deletion prefixes of the old word
  (`traces_leafProgramWord`, `traces_leafPhaseWord`);
* the weakening of a qualified Output to a normalized-error Output keeps its
  word (`traces_normalizedOutput_of_output`).

Nonclaims: no producer is restated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified.NoOBorn

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Boltzmann.Estimates.Section92ActualOBornEmptyEnds

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- **The trace conjunct gives the per-leaf hypothesis** of the Section 9.2
consumer, for a qualified Output. -/
theorem noOBornEmptyEndCore_of_traces_output {constants : Constants}
    {input : QualifiedSourceInput source family d epsilon} (output : Output constants input)
    (traces : ∀ β, (output.word.trace β).SplicesNoEmptyEnd) :
    NoOBornEmptyEndCore output.toPerLeafCore :=
  fun leaf => traces leaf.1

/-- **The trace conjunct gives the per-leaf hypothesis** of the Section 9.2
consumer, for a normalized-error Output (on its own `.regular` chart). -/
theorem noOBornEmptyEndCore_of_traces_normalizedOutput {constants : Constants}
    {input : Proposition97NormalizedError.SourceInput source d epsilon}
    (output : Proposition97NormalizedError.Output constants input)
    (traces : ∀ β, (output.word.trace β).SplicesNoEmptyEnd) :
    NoOBornEmptyEndCore (Proposition97NormalizedError.Output.toPerLeafCore output) :=
  fun leaf => traces leaf.1

/-- The leaf programs keep the deletion prefix of every old leaf. -/
theorem traces_leafProgramWord (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d)
    (programs : ∀ leaf : Leaf word, OperationTree (word.target leaf.1).incidence
      (Definition73RealAssociatedVariables d (word.target leaf.1).incidence))
    (certified : ∀ leaf, SplitCertified (programs leaf))
    (traces : ∀ β, (word.trace β).SplicesNoEmptyEnd) :
    ∀ β, ((leafProgramWord input word programs certified).trace β).SplicesNoEmptyEnd :=
  fun _ => traces _

/-- The leaf phases keep the deletion prefix of every old leaf. -/
theorem traces_leafPhaseWord (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d)
    (phases : ∀ leaf : Leaf word,
      CutStaged d (.leaf (word.target leaf.1) (word.trace leaf.1).target_wellFormed))
    (traces : ∀ β, (word.trace β).SplicesNoEmptyEnd) :
    ∀ β, ((leafPhaseWord input word phases).trace β).SplicesNoEmptyEnd :=
  fun _ => traces _

/-- The weakening to a normalized-error Output keeps the word. -/
theorem traces_normalizedOutput_of_output {constants : Constants}
    {input : Proposition97NormalizedError.SourceInput source d epsilon}
    (out : Output constants input.toQualifiedSourceInput)
    (traces : ∀ β, (out.word.trace β).SplicesNoEmptyEnd) :
    ∀ β, ((Proposition97ErrorFinale.normalizedOutput_of_output input out).word.trace β).SplicesNoEmptyEnd :=
  traces

end

end Boltzmann.HardSphere.Proposition97Qualified.NoOBorn
