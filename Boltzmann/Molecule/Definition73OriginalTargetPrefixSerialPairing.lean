module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixPorts

/-!
# Exact original serial pairing of strict-prefix ports

Locked source: arXiv:2408.07818v3, Definition 3.1(1)--(2),
Definitions 3.7--3.8 and 3.17, printed pages 25--30.

The genuine word-to-original port equivalence preserves AND reflects the
literal local serial-pair relation. The SAME decoded atom, exact bottom/top
sides and exact physical-line owner prove this, with both atom and line
injectivity coming from the already constructed equivalences. No common
ordered collision-slot convention or serial-pair premise is introduced.

The conclusion is atom-local. It does not identify two ports sharing a
word bond with the same original edge, erase original initial links, or
identify fixed original ends with free word ends. Fullness, global edge
transport, lifespans and prescribed-oracle acceptance are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Word" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Regular
local notation "WordRaw" => physicalCollisionWordRawIncidence Word
local notation "AtomEquiv" => definition73OriginalTargetPrefixAtomEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query

local notation "PortEquiv" => definition73OriginalTargetPrefixPortEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "LineEquiv" => definition73OriginalTargetPrefixLineEquiv
  hWF labels presentations tau hepsilon state hregular hD hinjective query

/-- Original and actual word ports form a serial pair at the SAME decoded
atom exactly together. This is the genuine local pairing, not merely
unordered pair membership or a comparison of branch counts. -/
theorem definition73OriginalTargetPrefixPortEquiv_serialPair_iff
    (atom : (WordRaw).Atom) (bottom top : (WordRaw).Port) :
    target.incidence.Definition73SerialPairAt ((AtomEquiv) atom).1
      ((PortEquiv) bottom).1 ((PortEquiv) top).1 ↔
      (WordRaw).Definition73SerialPairAt atom bottom top := by
  have atomAt (port : (WordRaw).Port) :
      target.incidence.portAtom ((PortEquiv) port).1 = ((AtomEquiv) atom).1 ↔
        (WordRaw).portAtom port = atom := by
    rw [definition73OriginalTargetPrefixPortEquiv_atom hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query port]
    constructor
    · intro equal
      exact (AtomEquiv).injective (Subtype.ext equal)
    · intro equal
      rw [equal]
  have sameLine :
      target.incidence.lineOfEdge (target.incidence.portEdge ((PortEquiv) bottom).1) =
        target.incidence.lineOfEdge (target.incidence.portEdge ((PortEquiv) top).1) ↔
      (WordRaw).lineOfEdge ((WordRaw).portEdge bottom) =
        (WordRaw).lineOfEdge ((WordRaw).portEdge top) := by
    rw [definition73OriginalTargetPrefixPortEquiv_line hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query bottom,
      definition73OriginalTargetPrefixPortEquiv_line hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query top]
    exact (LineEquiv).injective.eq_iff
  simp only [RawIncidence.Definition73SerialPairAt, RawIncidence.mem_bottomPortsAt,
    RawIncidence.mem_topPortsAt, atomAt, sameLine,
    definition73OriginalTargetPrefixPortEquiv_side]

end

end Boltzmann.Molecule.MoleculeData.WellFormed
