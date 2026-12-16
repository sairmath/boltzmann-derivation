module

public import Boltzmann.Molecule.Section14FixedTopCutStepLaw
public import Boltzmann.Molecule.Section14FixedTopPeelCertificate
public import Boltzmann.Molecule.Section14SelectedNativeIntegration
public import Boltzmann.Molecule.Section14TerminalWitnessReadback
public import Boltzmann.Molecule.Definition818ActualTerminalExecutionOrder

/-!
# The flat per-terminal form of a sided spine (node B4, F1--F3)

Locked arXiv:2408.07818v3, Definition 8.16 and (8.7), Proposition 8.14 and the
tree induction of Proposition 8.18 (printed pp. 72--74), for the sided spines of
Section 14.3 Point 5 (printed pp. 176--177).

A sided spine (`SidedSpine`) peels one single-atom fixed leaf per cut; its
terminals are the complete components of the leaves. This file states the flat
form consumed by the Section 14 word machinery:

* `PeelKind`, `terminalLeafKernel`: the leaf law of each kind (native top,
  native bottom, O-site) read on a terminal's OWN data;
* `sidedSpineTerminalKind`, `sidedSpineTerminalKernel`: the kind and law of the
  peel that produced each terminal;
* `SidedSpine.BaseSmall`: the innermost free molecule has at most one atom;
* `sidedSpineAtoms`: the peel order, innermost atom first, as original atoms;
* `SidedSpineFlatStatement` (F1): at EVERY fixed tuple and every initial
  terminal tuple, `ofReal (ε-factor) * ∫ G d(sidedSpineKernel)` is the ordered
  integral `Section14SelectedNativeIntegration.orderedIntegral` of the terminal
  laws in the terminal execution order;
* `SidedSpineOrderStatement` (F2): every terminal has exactly one atom, and the
  terminal enumeration follows the peel order;
* `SidedSpineFixedPortsStatement` (F3): the fixed ports of a terminal are the
  original ports of its atom that see an earlier atom (except the top port of a
  serial O line, which carries a free end) or carry an original fixed end.

Only definitions and statements; the proofs are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopCutStepLaw

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualCutTreeFinalComponentOrder
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed
open scoped ENNReal

noncomputable section

/-! ## Leaf laws on terminal data -/

/-- The kind of a single-atom leaf law. -/
inductive PeelKind
  | top
  | bottom
  | oSite
  deriving DecidableEq

/-- The leaf law of the given kind, read on a terminal's own data. -/
def terminalLeafKernel {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (kind : PeelKind) (d : ℕ) (epsilon : ℝ) (t : TerminalComponent tree) :
    Kernel (Definition73FixedPhaseConfiguration d (terminalData tree t).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence) :=
  match kind with
  | .top => fixedSideKernel (terminalData tree t) (terminalWellFormed tree t)
      (canonicalFamily (terminalWellFormed tree t)) .top d epsilon
  | .bottom => fixedSideKernel (terminalData tree t) (terminalWellFormed tree t)
      (canonicalFamily (terminalWellFormed tree t)) .bottom d epsilon
  | .oSite => oSiteLeafKernel (terminalData tree t) (terminalWellFormed tree t) d epsilon

instance isSFiniteKernel_terminalLeafKernel {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (kind : PeelKind) (d : ℕ) (epsilon : ℝ) (t : TerminalComponent tree) :
    IsSFiniteKernel (terminalLeafKernel tree kind d epsilon t) := by
  cases kind <;> (unfold terminalLeafKernel; infer_instance)

/-! ## Terminal kinds, kernels and atom order of a sided spine -/

/-- The kind of the peel that produced each terminal: the innermost free molecule
uses the native top law, each peel its own leaf law. -/
def sidedSpineTerminalKind {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) : TerminalComponent tree → PeelKind :=
  match spine with
  | .leaf _ _ => fun _ => .top
  | .peelTop _ _ _ next => fun t =>
      match t with
      | .inl t => sidedSpineTerminalKind next t
      | .inr _ => .top
  | .peelBottom _ _ _ _ next => fun t =>
      match t with
      | .inl t => sidedSpineTerminalKind next t
      | .inr _ => .bottom
  | .peelO _ _ _ next => fun t =>
      match t with
      | .inl t => sidedSpineTerminalKind next t
      | .inr _ => .oSite

/-- The law of each terminal of a sided spine, read on the terminal's own data. -/
def sidedSpineTerminalKernel {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) (d : ℕ) (epsilon : ℝ) (t : TerminalComponent tree) :
    Kernel (Definition73FixedPhaseConfiguration d (terminalData tree t).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence) :=
  terminalLeafKernel tree (sidedSpineTerminalKind spine t) d epsilon t

/-- The innermost free molecule of a sided spine has at most one atom. -/
def SidedSpine.BaseSmall {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} :
    SidedSpine tree → Prop
  | .leaf data _ => data.incidence.atomCount ≤ 1
  | .peelTop _ _ _ next => next.BaseSmall
  | .peelBottom _ _ _ _ next => next.BaseSmall
  | .peelO _ _ _ next => next.BaseSmall

/-- The peel order of a sided spine as original atoms, innermost first: the atoms
of the innermost free molecule, then the sites from the innermost peel outward.
Atoms of a free output are decoded to the original atoms they are. -/
def sidedSpineAtoms {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} :
    SidedSpine tree → List data.incidence.Atom
  | .leaf data _ => (Finset.univ : Finset data.incidence.Atom).toList
  | @SidedSpine.peelTop data wf site _ _ next =>
      (sidedSpineAtoms next).map (fun atom =>
        (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ++ [site]
  | @SidedSpine.peelBottom data wf site _ _ _ next =>
      (sidedSpineAtoms next).map (fun atom =>
        (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ++ [site]
  | @SidedSpine.peelO data wf site _ _ next =>
      (sidedSpineAtoms next).map (fun atom =>
        (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ++ [site]

/-! ## F1: the flat ordered-integral form -/

/-- **F1.** For a sided spine of a fixed-top molecule without empty ends whose
innermost free molecule has at most one atom, at EVERY fixed tuple and EVERY initial
terminal tuple, the ε-normalized integral of a measurable test against the spine
kernel is the ordered integral of the terminal laws (each read on the terminal's
own data at its inherited boundary, with its own ε-factor) in the terminal
execution order. -/
def SidedSpineFlatStatement : Prop :=
  ∀ {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} (spine : SidedSpine tree),
    (∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) →
    FixedEndsAreTop data → spine.BaseSmall →
    ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
    ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (G : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞), Measurable G →
    ∀ inputs : Section14SelectedNativeIntegration.Inputs tree d,
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          ∫⁻ state, G state ∂sidedSpineKernel spine d epsilon fixed =
        Section14SelectedNativeIntegration.orderedIntegral tree d id epsilon
          (sidedSpineTerminalKernel spine d epsilon) fixed
          (ActualTerminalExecutionOrder.terminalExecutionOrder tree) G inputs

/-! ## F2: one atom per terminal, in the peel order -/

/-- **F2.** For a sided spine of a molecule without empty ends whose innermost
free molecule has at most one atom: every terminal has exactly one atom, the
peel order lists every original atom once, and the terminal enumeration of the
terminal owning an atom is that atom's position in the peel order. -/
def SidedSpineOrderStatement : Prop :=
  ∀ {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} (spine : SidedSpine tree),
    (∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) → spine.BaseSmall →
    (∀ t : TerminalComponent tree, (terminalData tree t).incidence.atomCount = 1) ∧
      (sidedSpineAtoms spine).Nodup ∧ (∀ atom, atom ∈ sidedSpineAtoms spine) ∧
      ∀ atom : data.incidence.Atom,
        (terminalEquivFin tree (ActualTerminalAtomPartition.terminalOfOriginalAtom tree atom)).val =
          (sidedSpineAtoms spine).idxOf atom

/-! ## F3: the fixed ports of each terminal -/

/-- **F3.** For a sided spine of a molecule without empty ends whose innermost
free molecule has at most one atom, a port of a terminal carries a fixed end
exactly when its original port (of the terminal's atom `a`, with `E` the atoms
before `a` in the peel order) sees an atom of `E` along its maximal ov-segment
(except the top port of an O-atom line whose bottom port also sees `E`: a serial
line keeps a free top end and a bottom copy) or carries an original fixed end. -/
def SidedSpineFixedPortsStatement : Prop :=
  ∀ {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} (spine : SidedSpine tree),
    (∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) → spine.BaseSmall →
    ∀ (t : TerminalComponent tree) (p : (terminalData tree t).incidence.Port),
      let q := Section14TerminalWitnessReadback.originalPort tree t p
      let a := data.incidence.portAtom q
      let E := ((sidedSpineAtoms spine).takeWhile (· ≠ a)).toFinset
      ((terminalData tree t).incidence.edgeForm ((terminalData tree t).incidence.portEdge p) =
          .nonemptyEnd .fixed ↔
        (data.incidence.Section14SeesCut E q ∧
            ¬ (data.incidence.atomKind a = .O ∧ data.incidence.portSide q = .top ∧
              ∃ r : data.incidence.Port, data.incidence.SerialPortsAt q r ∧
                data.incidence.Section14SeesCut E r)) ∨
          data.incidence.edgeForm (data.incidence.portEdge q) = .nonemptyEnd .fixed)

end

end Boltzmann.Molecule.Section14FixedTopCutStepLaw
