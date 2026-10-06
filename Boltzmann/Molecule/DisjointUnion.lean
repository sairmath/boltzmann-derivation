module

public import Boltzmann.Molecule.Definition320
public import Boltzmann.Molecule.Isomorphism
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Disjoint unions of molecules

This file constructs the finite-carrier coproduct used when gluing two
independent molecule contributions.  Each carrier is the canonical
`Fin (m + n)` presentation of a sum, so the construction retains edge and
port multiplicities and cannot identify data belonging to different
summands.

The raw construction and its exact computation laws are independent of
well-formedness.  Layer and label data are added only under their necessary
compatibility hypotheses.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-- Mapping unordered pairs along an injective function is injective. -/
theorem sym2Map_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (Sym2.map f) := by
  intro first second h
  induction first using Sym2.inductionOn with
  | _ firstA firstB =>
      induction second using Sym2.inductionOn with
      | _ secondA secondB =>
          change Sym2.mk (f firstA) (f firstB) =
            Sym2.mk (f secondA) (f secondB) at h
          rw [Sym2.eq_iff] at h ⊢
          rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · exact Or.inl ⟨hf hA, hf hB⟩
          · exact Or.inr ⟨hf hA, hf hB⟩

/-- Unordered pairs mapped into disjoint ranges cannot be equal. -/
theorem sym2Map_ne_of_cross_ne {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hcross : ∀ a b, f a ≠ g b) (first : Sym2 α) (second : Sym2 β) :
    Sym2.map f first ≠ Sym2.map g second := by
  induction first using Sym2.inductionOn with
  | _ firstA firstB =>
      induction second using Sym2.inductionOn with
      | _ secondA secondB =>
          intro h
          change Sym2.mk (f firstA) (f firstB) =
            Sym2.mk (g secondA) (g secondB) at h
          rw [Sym2.eq_iff] at h
          rcases h with h | h
          · exact hcross firstA secondA h.1
          · exact hcross firstA secondB h.1

/-- Converting an injectively mapped list to a finset commutes with the
corresponding finset map. -/
theorem listToFinset_map_embedding {α β : Type*} [DecidableEq α]
    [DecidableEq β] (f : α ↪ β) (values : List α) :
    (values.map f).toFinset = values.toFinset.map f := by
  ext value
  simp [Finset.mem_map]

/-- Canonical additive naming for two finite identity carriers. -/
def identitySumEquiv (kind : CarrierKind) (leftCount rightCount : ℕ) :
    Identity kind leftCount ⊕ Identity kind rightCount ≃
      Identity kind (leftCount + rightCount) :=
  (Equiv.sumCongr Identity.equivFin Identity.equivFin).trans
    (finSumFinEquiv.trans Identity.equivFin.symm)

namespace RawIncidence

/-- Canonical atom naming in a disjoint union. -/
def disjointUnionAtomEquiv (left right : RawIncidence) :
    left.Atom ⊕ right.Atom ≃ AtomId (left.atomCount + right.atomCount) :=
  identitySumEquiv .atom left.atomCount right.atomCount

/-- Canonical edge naming in a disjoint union. -/
def disjointUnionEdgeEquiv (left right : RawIncidence) :
    left.Edge ⊕ right.Edge ≃ EdgeId (left.edgeCount + right.edgeCount) :=
  identitySumEquiv .edge left.edgeCount right.edgeCount

/-- Canonical port naming in a disjoint union. -/
def disjointUnionPortEquiv (left right : RawIncidence) :
    left.Port ⊕ right.Port ≃ PortId (left.portCount + right.portCount) :=
  identitySumEquiv .port left.portCount right.portCount

/-- Canonical particle-line naming in a disjoint union. -/
def disjointUnionLineEquiv (left right : RawIncidence) :
    left.Line ⊕ right.Line ≃ LineId (left.lineCount + right.lineCount) :=
  identitySumEquiv .line left.lineCount right.lineCount

/-- Canonical initial-link naming in a disjoint union. -/
def disjointUnionLinkEquiv (left right : RawIncidence) :
    left.Link ⊕ right.Link ≃ LinkId (left.linkCount + right.linkCount) :=
  identitySumEquiv .link left.linkCount right.linkCount

/-- Left atom injection into the canonical finite coproduct. -/
def inlAtom (left right : RawIncidence) :
    left.Atom ↪ AtomId (left.atomCount + right.atomCount) :=
  ⟨fun atom => disjointUnionAtomEquiv left right (.inl atom),
    fun _ _ h => Sum.inl.inj ((disjointUnionAtomEquiv left right).injective h)⟩

/-- Right atom injection into the canonical finite coproduct. -/
def inrAtom (left right : RawIncidence) :
    right.Atom ↪ AtomId (left.atomCount + right.atomCount) :=
  ⟨fun atom => disjointUnionAtomEquiv left right (.inr atom),
    fun _ _ h => Sum.inr.inj ((disjointUnionAtomEquiv left right).injective h)⟩

/-- Left edge injection into the canonical finite coproduct. -/
def inlEdge (left right : RawIncidence) :
    left.Edge ↪ EdgeId (left.edgeCount + right.edgeCount) :=
  ⟨fun edge => disjointUnionEdgeEquiv left right (.inl edge),
    fun _ _ h => Sum.inl.inj ((disjointUnionEdgeEquiv left right).injective h)⟩

/-- Right edge injection into the canonical finite coproduct. -/
def inrEdge (left right : RawIncidence) :
    right.Edge ↪ EdgeId (left.edgeCount + right.edgeCount) :=
  ⟨fun edge => disjointUnionEdgeEquiv left right (.inr edge),
    fun _ _ h => Sum.inr.inj ((disjointUnionEdgeEquiv left right).injective h)⟩

/-- Left port injection into the canonical finite coproduct. -/
def inlPort (left right : RawIncidence) :
    left.Port ↪ PortId (left.portCount + right.portCount) :=
  ⟨fun port => disjointUnionPortEquiv left right (.inl port),
    fun _ _ h => Sum.inl.inj ((disjointUnionPortEquiv left right).injective h)⟩

/-- Right port injection into the canonical finite coproduct. -/
def inrPort (left right : RawIncidence) :
    right.Port ↪ PortId (left.portCount + right.portCount) :=
  ⟨fun port => disjointUnionPortEquiv left right (.inr port),
    fun _ _ h => Sum.inr.inj ((disjointUnionPortEquiv left right).injective h)⟩

/-- Left line injection into the canonical finite coproduct. -/
def inlLine (left right : RawIncidence) :
    left.Line ↪ LineId (left.lineCount + right.lineCount) :=
  ⟨fun line => disjointUnionLineEquiv left right (.inl line),
    fun _ _ h => Sum.inl.inj ((disjointUnionLineEquiv left right).injective h)⟩

/-- Right line injection into the canonical finite coproduct. -/
def inrLine (left right : RawIncidence) :
    right.Line ↪ LineId (left.lineCount + right.lineCount) :=
  ⟨fun line => disjointUnionLineEquiv left right (.inr line),
    fun _ _ h => Sum.inr.inj ((disjointUnionLineEquiv left right).injective h)⟩

/-- Left link injection into the canonical finite coproduct. -/
def inlLink (left right : RawIncidence) :
    left.Link ↪ LinkId (left.linkCount + right.linkCount) :=
  ⟨fun link => disjointUnionLinkEquiv left right (.inl link),
    fun _ _ h => Sum.inl.inj ((disjointUnionLinkEquiv left right).injective h)⟩

/-- Right link injection into the canonical finite coproduct. -/
def inrLink (left right : RawIncidence) :
    right.Link ↪ LinkId (left.linkCount + right.linkCount) :=
  ⟨fun link => disjointUnionLinkEquiv left right (.inr link),
    fun _ _ h => Sum.inr.inj ((disjointUnionLinkEquiv left right).injective h)⟩

/-- The actual finite-carrier disjoint union of two raw incidence structures. -/
abbrev disjointUnion (left right : RawIncidence) : RawIncidence where
  atomCount := left.atomCount + right.atomCount
  edgeCount := left.edgeCount + right.edgeCount
  portCount := left.portCount + right.portCount
  lineCount := left.lineCount + right.lineCount
  linkCount := left.linkCount + right.linkCount
  atomKind atom :=
    match (disjointUnionAtomEquiv left right).symm atom with
    | .inl source => left.atomKind source
    | .inr source => right.atomKind source
  edgeForm edge :=
    match (disjointUnionEdgeEquiv left right).symm edge with
    | .inl source => left.edgeForm source
    | .inr source => right.edgeForm source
  portEdge port :=
    match (disjointUnionPortEquiv left right).symm port with
    | .inl source => inlEdge left right (left.portEdge source)
    | .inr source => inrEdge left right (right.portEdge source)
  portAtom port :=
    match (disjointUnionPortEquiv left right).symm port with
    | .inl source => inlAtom left right (left.portAtom source)
    | .inr source => inrAtom left right (right.portAtom source)
  portSide port :=
    match (disjointUnionPortEquiv left right).symm port with
    | .inl source => left.portSide source
    | .inr source => right.portSide source
  lineOfEdge edge :=
    match (disjointUnionEdgeEquiv left right).symm edge with
    | .inl source => inlLine left right (left.lineOfEdge source)
    | .inr source => inrLine left right (right.lineOfEdge source)

@[simp] theorem disjointUnion_atomCount (left right : RawIncidence) :
    (disjointUnion left right).atomCount = left.atomCount + right.atomCount :=
  rfl

@[simp] theorem disjointUnion_edgeCount (left right : RawIncidence) :
    (disjointUnion left right).edgeCount = left.edgeCount + right.edgeCount :=
  rfl

@[simp] theorem disjointUnion_portCount (left right : RawIncidence) :
    (disjointUnion left right).portCount = left.portCount + right.portCount :=
  rfl

@[simp] theorem disjointUnion_lineCount (left right : RawIncidence) :
    (disjointUnion left right).lineCount = left.lineCount + right.lineCount :=
  rfl

@[simp] theorem disjointUnion_linkCount (left right : RawIncidence) :
    (disjointUnion left right).linkCount = left.linkCount + right.linkCount :=
  rfl

@[simp] theorem disjointUnion_atomKind_inl (left right : RawIncidence)
    (atom : left.Atom) :
    (disjointUnion left right).atomKind (inlAtom left right atom) =
      left.atomKind atom := by
  simp [inlAtom]

@[simp] theorem disjointUnion_atomKind_inr (left right : RawIncidence)
    (atom : right.Atom) :
    (disjointUnion left right).atomKind (inrAtom left right atom) =
      right.atomKind atom := by
  simp [inrAtom]

@[simp] theorem disjointUnion_edgeForm_inl (left right : RawIncidence)
    (edge : left.Edge) :
    (disjointUnion left right).edgeForm (inlEdge left right edge) =
      left.edgeForm edge := by
  simp [inlEdge]

@[simp] theorem disjointUnion_edgeForm_inr (left right : RawIncidence)
    (edge : right.Edge) :
    (disjointUnion left right).edgeForm (inrEdge left right edge) =
      right.edgeForm edge := by
  simp [inrEdge]

@[simp] theorem disjointUnion_portEdge_inl (left right : RawIncidence)
    (port : left.Port) :
    (disjointUnion left right).portEdge (inlPort left right port) =
      inlEdge left right (left.portEdge port) := by
  simp [inlPort]

@[simp] theorem disjointUnion_portEdge_inr (left right : RawIncidence)
    (port : right.Port) :
    (disjointUnion left right).portEdge (inrPort left right port) =
      inrEdge left right (right.portEdge port) := by
  simp [inrPort]

@[simp] theorem disjointUnion_portAtom_inl (left right : RawIncidence)
    (port : left.Port) :
    (disjointUnion left right).portAtom (inlPort left right port) =
      inlAtom left right (left.portAtom port) := by
  simp [inlPort]

@[simp] theorem disjointUnion_portAtom_inr (left right : RawIncidence)
    (port : right.Port) :
    (disjointUnion left right).portAtom (inrPort left right port) =
      inrAtom left right (right.portAtom port) := by
  simp [inrPort]

@[simp] theorem disjointUnion_portSide_inl (left right : RawIncidence)
    (port : left.Port) :
    (disjointUnion left right).portSide (inlPort left right port) =
      left.portSide port := by
  simp [inlPort]

@[simp] theorem disjointUnion_portSide_inr (left right : RawIncidence)
    (port : right.Port) :
    (disjointUnion left right).portSide (inrPort left right port) =
      right.portSide port := by
  simp [inrPort]

@[simp] theorem disjointUnion_lineOfEdge_inl (left right : RawIncidence)
    (edge : left.Edge) :
    (disjointUnion left right).lineOfEdge (inlEdge left right edge) =
      inlLine left right (left.lineOfEdge edge) := by
  simp [inlEdge]

@[simp] theorem disjointUnion_lineOfEdge_inr (left right : RawIncidence)
    (edge : right.Edge) :
    (disjointUnion left right).lineOfEdge (inrEdge left right edge) =
      inrLine left right (right.lineOfEdge edge) := by
  simp [inrEdge]

/-- Every union atom has a unique left-or-right source name. -/
theorem disjointUnion_atom_cases (left right : RawIncidence)
    (motive : (disjointUnion left right).Atom → Prop)
    (inl : ∀ atom, motive (inlAtom left right atom))
    (inr : ∀ atom, motive (inrAtom left right atom))
    (atom : (disjointUnion left right).Atom) : motive atom := by
  obtain ⟨source, rfl⟩ := (disjointUnionAtomEquiv left right).surjective atom
  cases source with
  | inl atom => exact inl atom
  | inr atom => exact inr atom

/-- Every union edge has a unique left-or-right source name. -/
theorem disjointUnion_edge_cases (left right : RawIncidence)
    (motive : (disjointUnion left right).Edge → Prop)
    (inl : ∀ edge, motive (inlEdge left right edge))
    (inr : ∀ edge, motive (inrEdge left right edge))
    (edge : (disjointUnion left right).Edge) : motive edge := by
  obtain ⟨source, rfl⟩ := (disjointUnionEdgeEquiv left right).surjective edge
  cases source with
  | inl edge => exact inl edge
  | inr edge => exact inr edge

/-- Every union port has a unique left-or-right source name. -/
theorem disjointUnion_port_cases (left right : RawIncidence)
    (motive : (disjointUnion left right).Port → Prop)
    (inl : ∀ port, motive (inlPort left right port))
    (inr : ∀ port, motive (inrPort left right port))
    (port : (disjointUnion left right).Port) : motive port := by
  obtain ⟨source, rfl⟩ := (disjointUnionPortEquiv left right).surjective port
  cases source with
  | inl port => exact inl port
  | inr port => exact inr port

/-- Every union line has a unique left-or-right source name. -/
theorem disjointUnion_line_cases (left right : RawIncidence)
    (motive : (disjointUnion left right).Line → Prop)
    (inl : ∀ line, motive (inlLine left right line))
    (inr : ∀ line, motive (inrLine left right line))
    (line : (disjointUnion left right).Line) : motive line := by
  obtain ⟨source, rfl⟩ := (disjointUnionLineEquiv left right).surjective line
  cases source with
  | inl line => exact inl line
  | inr line => exact inr line

/-- Every union link has a unique left-or-right source name. -/
theorem disjointUnion_link_cases (left right : RawIncidence)
    (motive : (disjointUnion left right).Link → Prop)
    (inl : ∀ link, motive (inlLink left right link))
    (inr : ∀ link, motive (inrLink left right link))
    (link : (disjointUnion left right).Link) : motive link := by
  obtain ⟨source, rfl⟩ := (disjointUnionLinkEquiv left right).surjective link
  cases source with
  | inl link => exact inl link
  | inr link => exact inr link

theorem inlEdge_ne_inrEdge (left right : RawIncidence)
    (leftEdge : left.Edge) (rightEdge : right.Edge) :
    inlEdge left right leftEdge ≠ inrEdge left right rightEdge := by
  intro h
  have := (disjointUnionEdgeEquiv left right).injective h
  cases this

theorem inlAtom_ne_inrAtom (left right : RawIncidence)
    (leftAtom : left.Atom) (rightAtom : right.Atom) :
    inlAtom left right leftAtom ≠ inrAtom left right rightAtom := by
  intro h
  have := (disjointUnionAtomEquiv left right).injective h
  cases this

theorem inlPort_ne_inrPort (left right : RawIncidence)
    (leftPort : left.Port) (rightPort : right.Port) :
    inlPort left right leftPort ≠ inrPort left right rightPort := by
  intro h
  have := (disjointUnionPortEquiv left right).injective h
  cases this

theorem inlLine_ne_inrLine (left right : RawIncidence)
    (leftLine : left.Line) (rightLine : right.Line) :
    inlLine left right leftLine ≠ inrLine left right rightLine := by
  intro h
  have := (disjointUnionLineEquiv left right).injective h
  cases this

theorem inlLink_ne_inrLink (left right : RawIncidence)
    (leftLink : left.Link) (rightLink : right.Link) :
    inlLink left right leftLink ≠ inrLink left right rightLink := by
  intro h
  have := (disjointUnionLinkEquiv left right).injective h
  cases this

@[simp] theorem disjointUnion_portsOfEdge_inl (left right : RawIncidence)
    (edge : left.Edge) :
    (disjointUnion left right).portsOfEdge (inlEdge left right edge) =
      (left.portsOfEdge edge).map (inlPort left right) := by
  ext port
  apply disjointUnion_port_cases left right (fun port =>
    (port ∈ (disjointUnion left right).portsOfEdge (inlEdge left right edge)) ↔
      port ∈ (left.portsOfEdge edge).map (inlPort left right))
  · intro source
    rw [Finset.mem_map' (inlPort left right)]
    simp [inlPort, inlEdge]
  · intro source
    rw [Finset.mem_map]
    simp [inlPort, inrPort, inlEdge, inrEdge]

@[simp] theorem disjointUnion_portsOfEdge_inr (left right : RawIncidence)
    (edge : right.Edge) :
    (disjointUnion left right).portsOfEdge (inrEdge left right edge) =
      (right.portsOfEdge edge).map (inrPort left right) := by
  ext port
  apply disjointUnion_port_cases left right (fun port =>
    (port ∈ (disjointUnion left right).portsOfEdge (inrEdge left right edge)) ↔
      port ∈ (right.portsOfEdge edge).map (inrPort left right))
  · intro source
    rw [Finset.mem_map]
    simp [inlPort, inrPort, inlEdge, inrEdge]
  · intro source
    rw [Finset.mem_map' (inrPort left right)]
    simp [inrPort, inrEdge]

@[simp] theorem disjointUnion_topPortsAt_inl (left right : RawIncidence)
    (atom : left.Atom) :
    (disjointUnion left right).topPortsAt (inlAtom left right atom) =
      (left.topPortsAt atom).map (inlPort left right) := by
  ext port
  apply disjointUnion_port_cases left right (fun port =>
    (port ∈ (disjointUnion left right).topPortsAt (inlAtom left right atom)) ↔
      port ∈ (left.topPortsAt atom).map (inlPort left right))
  · intro source
    rw [Finset.mem_map' (inlPort left right)]
    simp [inlPort, inlAtom]
  · intro source
    rw [Finset.mem_map]
    simp [inlPort, inrPort, inlAtom, inrAtom]

@[simp] theorem disjointUnion_topPortsAt_inr (left right : RawIncidence)
    (atom : right.Atom) :
    (disjointUnion left right).topPortsAt (inrAtom left right atom) =
      (right.topPortsAt atom).map (inrPort left right) := by
  ext port
  apply disjointUnion_port_cases left right (fun port =>
    (port ∈ (disjointUnion left right).topPortsAt (inrAtom left right atom)) ↔
      port ∈ (right.topPortsAt atom).map (inrPort left right))
  · intro source
    rw [Finset.mem_map]
    simp [inlPort, inrPort, inlAtom, inrAtom]
  · intro source
    rw [Finset.mem_map' (inrPort left right)]
    simp [inrPort, inrAtom]

@[simp] theorem disjointUnion_bottomPortsAt_inl (left right : RawIncidence)
    (atom : left.Atom) :
    (disjointUnion left right).bottomPortsAt (inlAtom left right atom) =
      (left.bottomPortsAt atom).map (inlPort left right) := by
  ext port
  apply disjointUnion_port_cases left right (fun port =>
    (port ∈ (disjointUnion left right).bottomPortsAt (inlAtom left right atom)) ↔
      port ∈ (left.bottomPortsAt atom).map (inlPort left right))
  · intro source
    rw [Finset.mem_map' (inlPort left right)]
    simp [inlPort, inlAtom]
  · intro source
    rw [Finset.mem_map]
    simp [inlPort, inrPort, inlAtom, inrAtom]

@[simp] theorem disjointUnion_bottomPortsAt_inr (left right : RawIncidence)
    (atom : right.Atom) :
    (disjointUnion left right).bottomPortsAt (inrAtom left right atom) =
      (right.bottomPortsAt atom).map (inrPort left right) := by
  ext port
  apply disjointUnion_port_cases left right (fun port =>
    (port ∈ (disjointUnion left right).bottomPortsAt (inrAtom left right atom)) ↔
      port ∈ (right.bottomPortsAt atom).map (inrPort left right))
  · intro source
    rw [Finset.mem_map]
    simp [inlPort, inrPort, inlAtom, inrAtom]
  · intro source
    rw [Finset.mem_map' (inrPort left right)]
    simp [inrPort, inrAtom]

@[simp] theorem disjointUnion_edgesOfLine_inl (left right : RawIncidence)
    (line : left.Line) :
    (disjointUnion left right).edgesOfLine (inlLine left right line) =
      (left.edgesOfLine line).map (inlEdge left right) := by
  ext edge
  apply disjointUnion_edge_cases left right (fun edge =>
    (edge ∈ (disjointUnion left right).edgesOfLine (inlLine left right line)) ↔
      edge ∈ (left.edgesOfLine line).map (inlEdge left right))
  · intro source
    rw [Finset.mem_map' (inlEdge left right)]
    simp [inlEdge, inlLine]
  · intro source
    rw [Finset.mem_map]
    simp [inlEdge, inrEdge, inlLine, inrLine]

@[simp] theorem disjointUnion_edgesOfLine_inr (left right : RawIncidence)
    (line : right.Line) :
    (disjointUnion left right).edgesOfLine (inrLine left right line) =
      (right.edgesOfLine line).map (inrEdge left right) := by
  ext edge
  apply disjointUnion_edge_cases left right (fun edge =>
    (edge ∈ (disjointUnion left right).edgesOfLine (inrLine left right line)) ↔
      edge ∈ (right.edgesOfLine line).map (inrEdge left right))
  · intro source
    rw [Finset.mem_map]
    simp [inlEdge, inrEdge, inlLine, inrLine]
  · intro source
    rw [Finset.mem_map' (inrEdge left right)]
    simp [inrEdge, inrLine]

/-- Atom valence is inherited componentwise by a disjoint union. -/
theorem disjointUnion_atomsHaveTwoTopPorts (left right : RawIncidence)
    (hleft : left.AtomsHaveTwoTopPorts)
    (hright : right.AtomsHaveTwoTopPorts) :
    (disjointUnion left right).AtomsHaveTwoTopPorts := by
  intro atom
  apply disjointUnion_atom_cases left right
      (fun atom => ((disjointUnion left right).topPortsAt atom).card = 2)
  · intro source
    simp [hleft source]
  · intro source
    simp [hright source]

/-- Bottom atom valence is inherited componentwise by a disjoint union. -/
theorem disjointUnion_atomsHaveTwoBottomPorts (left right : RawIncidence)
    (hleft : left.AtomsHaveTwoBottomPorts)
    (hright : right.AtomsHaveTwoBottomPorts) :
    (disjointUnion left right).AtomsHaveTwoBottomPorts := by
  intro atom
  apply disjointUnion_atom_cases left right
      (fun atom => ((disjointUnion left right).bottomPortsAt atom).card = 2)
  · intro source
    simp [hleft source]
  · intro source
    simp [hright source]

/-- Nonempty-end arity is inherited componentwise by a disjoint union. -/
theorem disjointUnion_nonemptyEndsHaveOnePort (left right : RawIncidence)
    (hleft : left.NonemptyEndsHaveOnePort)
    (hright : right.NonemptyEndsHaveOnePort) :
    (disjointUnion left right).NonemptyEndsHaveOnePort := by
  intro edge status hedge
  apply disjointUnion_edge_cases left right
      (fun edge => (disjointUnion left right).edgeForm edge = .nonemptyEnd status →
        ((disjointUnion left right).portsOfEdge edge).card = 1)
  · intro source hsource
    have hs : left.edgeForm source = .nonemptyEnd status := by
      simpa [inlEdge] using hsource
    simpa using hleft source status hs
  · intro source hsource
    have hs : right.edgeForm source = .nonemptyEnd status := by
      simpa [inrEdge] using hsource
    simpa using hright source status hs
  · exact hedge

/-- Empty-end arity is inherited componentwise by a disjoint union. -/
theorem disjointUnion_emptyEndsHaveNoPorts (left right : RawIncidence)
    (hleft : left.EmptyEndsHaveNoPorts)
    (hright : right.EmptyEndsHaveNoPorts) :
    (disjointUnion left right).EmptyEndsHaveNoPorts := by
  intro edge hedge
  apply disjointUnion_edge_cases left right
      (fun edge => (disjointUnion left right).edgeForm edge = .emptyEnd →
        ((disjointUnion left right).portsOfEdge edge).card = 0)
  · intro source hsource
    have hs : left.edgeForm source = .emptyEnd := by
      simpa [inlEdge] using hsource
    simpa using hleft source hs
  · intro source hsource
    have hs : right.edgeForm source = .emptyEnd := by
      simpa [inrEdge] using hsource
    simpa using hright source hs
  · exact hedge

/-- A left bottom end remains a bottom end in the disjoint union. -/
theorem disjointUnion_isBottomEnd_inl (left right : RawIncidence)
    {edge : left.Edge} (h : left.IsBottomEnd edge) :
    (disjointUnion left right).IsBottomEnd (inlEdge left right edge) := by
  rw [(disjointUnion left right).isBottomEnd_iff]
  rcases (left.isBottomEnd_iff edge).1 h with
    ⟨hend, hempty | ⟨port, hport, hside⟩⟩
  · refine ⟨?_, Or.inl ?_⟩
    · simpa [inlEdge] using hend
    · simpa [inlEdge] using hempty
  · refine ⟨?_, Or.inr ⟨inlPort left right port, ?_, ?_⟩⟩
    · simpa [inlEdge] using hend
    · rw [disjointUnion_portsOfEdge_inl, Finset.mem_map' (inlPort left right)]
      exact hport
    · simpa [inlPort] using hside

/-- A right bottom end remains a bottom end in the disjoint union. -/
theorem disjointUnion_isBottomEnd_inr (left right : RawIncidence)
    {edge : right.Edge} (h : right.IsBottomEnd edge) :
    (disjointUnion left right).IsBottomEnd (inrEdge left right edge) := by
  rw [(disjointUnion left right).isBottomEnd_iff]
  rcases (right.isBottomEnd_iff edge).1 h with
    ⟨hend, hempty | ⟨port, hport, hside⟩⟩
  · refine ⟨?_, Or.inl ?_⟩
    · simpa [inrEdge] using hend
    · simpa [inrEdge] using hempty
  · refine ⟨?_, Or.inr ⟨inrPort left right port, ?_, ?_⟩⟩
    · simpa [inrEdge] using hend
    · rw [disjointUnion_portsOfEdge_inr, Finset.mem_map' (inrPort left right)]
      exact hport
    · simpa [inrPort] using hside

/-- Exact reflection of the bottom-end predicate for a left edge. -/
theorem disjointUnion_isBottomEnd_inl_iff (left right : RawIncidence)
    (edge : left.Edge) :
    (disjointUnion left right).IsBottomEnd (inlEdge left right edge) ↔
      left.IsBottomEnd edge := by
  constructor
  · intro h
    rw [(disjointUnion left right).isBottomEnd_iff] at h
    rw [left.isBottomEnd_iff]
    rcases h with ⟨hend, hempty | ⟨port, hport, hside⟩⟩
    · exact ⟨by simpa [inlEdge] using hend,
        Or.inl (by simpa [inlEdge] using hempty)⟩
    · rw [disjointUnion_portsOfEdge_inl, Finset.mem_map] at hport
      rcases hport with ⟨source, hsource, rfl⟩
      exact ⟨by simpa [inlEdge] using hend,
        Or.inr ⟨source, hsource, by simpa [inlPort] using hside⟩⟩
  · exact disjointUnion_isBottomEnd_inl left right

/-- Exact reflection of the bottom-end predicate for a right edge. -/
theorem disjointUnion_isBottomEnd_inr_iff (left right : RawIncidence)
    (edge : right.Edge) :
    (disjointUnion left right).IsBottomEnd (inrEdge left right edge) ↔
      right.IsBottomEnd edge := by
  constructor
  · intro h
    rw [(disjointUnion left right).isBottomEnd_iff] at h
    rw [right.isBottomEnd_iff]
    rcases h with ⟨hend, hempty | ⟨port, hport, hside⟩⟩
    · exact ⟨by simpa [inrEdge] using hend,
        Or.inl (by simpa [inrEdge] using hempty)⟩
    · rw [disjointUnion_portsOfEdge_inr, Finset.mem_map] at hport
      rcases hport with ⟨source, hsource, rfl⟩
      exact ⟨by simpa [inrEdge] using hend,
        Or.inr ⟨source, hsource, by simpa [inrPort] using hside⟩⟩
  · exact disjointUnion_isBottomEnd_inr left right

/-- Exact preservation and reflection of the top-end predicate for a left
edge. -/
theorem disjointUnion_isTopEnd_inl_iff (left right : RawIncidence)
    (edge : left.Edge) :
    (disjointUnion left right).IsTopEnd (inlEdge left right edge) ↔
      left.IsTopEnd edge := by
  rw [(disjointUnion left right).isTopEnd_iff, left.isTopEnd_iff]
  constructor
  · rintro ⟨hend, hempty | ⟨port, hport, hside⟩⟩
    · exact ⟨by simpa [inlEdge] using hend,
        Or.inl (by simpa [inlEdge] using hempty)⟩
    · rw [disjointUnion_portsOfEdge_inl, Finset.mem_map] at hport
      rcases hport with ⟨source, hsource, rfl⟩
      exact ⟨by simpa [inlEdge] using hend,
        Or.inr ⟨source, hsource, by simpa [inlPort] using hside⟩⟩
  · rintro ⟨hend, hempty | ⟨port, hport, hside⟩⟩
    · exact ⟨by simpa [inlEdge] using hend,
        Or.inl (by simpa [inlEdge] using hempty)⟩
    · exact ⟨by simpa [inlEdge] using hend,
        Or.inr ⟨inlPort left right port,
          by simpa using hport, by simpa [inlPort] using hside⟩⟩

/-- Exact preservation and reflection of the top-end predicate for a right
edge. -/
theorem disjointUnion_isTopEnd_inr_iff (left right : RawIncidence)
    (edge : right.Edge) :
    (disjointUnion left right).IsTopEnd (inrEdge left right edge) ↔
      right.IsTopEnd edge := by
  rw [(disjointUnion left right).isTopEnd_iff, right.isTopEnd_iff]
  constructor
  · rintro ⟨hend, hempty | ⟨port, hport, hside⟩⟩
    · exact ⟨by simpa [inrEdge] using hend,
        Or.inl (by simpa [inrEdge] using hempty)⟩
    · rw [disjointUnion_portsOfEdge_inr, Finset.mem_map] at hport
      rcases hport with ⟨source, hsource, rfl⟩
      exact ⟨by simpa [inrEdge] using hend,
        Or.inr ⟨source, hsource, by simpa [inrPort] using hside⟩⟩
  · rintro ⟨hend, hempty | ⟨port, hport, hside⟩⟩
    · exact ⟨by simpa [inrEdge] using hend,
        Or.inl (by simpa [inrEdge] using hempty)⟩
    · exact ⟨by simpa [inrEdge] using hend,
        Or.inr ⟨inrPort left right port,
          by simpa using hport, by simpa [inrPort] using hside⟩⟩

@[simp] theorem disjointUnion_bottomEndsOfLine_inl
    (left right : RawIncidence) (line : left.Line) :
    (disjointUnion left right).bottomEndsOfLine (inlLine left right line) =
      (left.bottomEndsOfLine line).map (inlEdge left right) := by
  ext edge
  apply disjointUnion_edge_cases left right (fun edge =>
    (edge ∈ (disjointUnion left right).bottomEndsOfLine
        (inlLine left right line)) ↔
      edge ∈ (left.bottomEndsOfLine line).map (inlEdge left right))
  · intro source
    rw [Finset.mem_map' (inlEdge left right)]
    rw [(disjointUnion left right).mem_bottomEndsOfLine,
      left.mem_bottomEndsOfLine, disjointUnion_isBottomEnd_inl_iff,
      disjointUnion_lineOfEdge_inl]
    simp [inlLine]
  · intro source
    rw [Finset.mem_map]
    simp [inlEdge, inrEdge, inlLine, inrLine]

@[simp] theorem disjointUnion_bottomEndsOfLine_inr
    (left right : RawIncidence) (line : right.Line) :
    (disjointUnion left right).bottomEndsOfLine (inrLine left right line) =
      (right.bottomEndsOfLine line).map (inrEdge left right) := by
  ext edge
  apply disjointUnion_edge_cases left right (fun edge =>
    (edge ∈ (disjointUnion left right).bottomEndsOfLine
        (inrLine left right line)) ↔
      edge ∈ (right.bottomEndsOfLine line).map (inrEdge left right))
  · intro source
    rw [Finset.mem_map]
    simp [inlEdge, inrEdge, inlLine, inrLine]
  · intro source
    rw [Finset.mem_map' (inrEdge left right)]
    rw [(disjointUnion left right).mem_bottomEndsOfLine,
      right.mem_bottomEndsOfLine, disjointUnion_isBottomEnd_inr_iff,
      disjointUnion_lineOfEdge_inr]
    simp [inrLine]

@[simp] theorem disjointUnion_topEndsOfLine_inl
    (left right : RawIncidence) (line : left.Line) :
    (disjointUnion left right).topEndsOfLine (inlLine left right line) =
      (left.topEndsOfLine line).map (inlEdge left right) := by
  ext edge
  apply disjointUnion_edge_cases left right (fun edge =>
    (edge ∈ (disjointUnion left right).topEndsOfLine
        (inlLine left right line)) ↔
      edge ∈ (left.topEndsOfLine line).map (inlEdge left right))
  · intro source
    rw [Finset.mem_map' (inlEdge left right)]
    rw [(disjointUnion left right).mem_topEndsOfLine,
      left.mem_topEndsOfLine, disjointUnion_isTopEnd_inl_iff,
      disjointUnion_lineOfEdge_inl]
    simp [inlLine]
  · intro source
    rw [Finset.mem_map]
    simp [inlEdge, inrEdge, inlLine, inrLine]

@[simp] theorem disjointUnion_topEndsOfLine_inr
    (left right : RawIncidence) (line : right.Line) :
    (disjointUnion left right).topEndsOfLine (inrLine left right line) =
      (right.topEndsOfLine line).map (inrEdge left right) := by
  ext edge
  apply disjointUnion_edge_cases left right (fun edge =>
    (edge ∈ (disjointUnion left right).topEndsOfLine
        (inrLine left right line)) ↔
      edge ∈ (right.topEndsOfLine line).map (inrEdge left right))
  · intro source
    rw [Finset.mem_map]
    simp [inlEdge, inrEdge, inlLine, inrLine]
  · intro source
    rw [Finset.mem_map' (inrEdge left right)]
    rw [(disjointUnion left right).mem_topEndsOfLine,
      right.mem_topEndsOfLine, disjointUnion_isTopEnd_inr_iff,
      disjointUnion_lineOfEdge_inr]
    simp [inrLine]

/-- Unique line ends are inherited componentwise. -/
theorem disjointUnionLineEndWellFormed (left right : RawIncidence)
    (hleft : left.LineEndWellFormed)
    (hright : right.LineEndWellFormed) :
    (disjointUnion left right).LineEndWellFormed where
  bottomEnd_card line := by
    apply disjointUnion_line_cases left right
        (fun line => ((disjointUnion left right).bottomEndsOfLine line).card = 1)
    · intro source
      simp [hleft.bottomEnd_card source]
    · intro source
      simp [hright.bottomEnd_card source]
  topEnd_card line := by
    apply disjointUnion_line_cases left right
        (fun line => ((disjointUnion left right).topEndsOfLine line).card = 1)
    · intro source
      simp [hleft.topEnd_card source]
    · intro source
      simp [hright.topEnd_card source]

@[simp] theorem disjointUnion_portsOfEdgeOnSide_inl
    (left right : RawIncidence) (edge : left.Edge) (side : Side) :
    (disjointUnion left right).portsOfEdgeOnSide
        (inlEdge left right edge) side =
      (left.portsOfEdgeOnSide edge side).map (inlPort left right) := by
  ext port
  apply disjointUnion_port_cases left right (fun port =>
    (port ∈ (disjointUnion left right).portsOfEdgeOnSide
        (inlEdge left right edge) side) ↔
      port ∈ (left.portsOfEdgeOnSide edge side).map (inlPort left right))
  · intro source
    rw [Finset.mem_map' (inlPort left right),
      (disjointUnion left right).mem_portsOfEdgeOnSide,
      left.mem_portsOfEdgeOnSide]
    simp [inlPort, inlEdge]
  · intro source
    rw [Finset.mem_map]
    simp [inlPort, inrPort, inlEdge, inrEdge]

@[simp] theorem disjointUnion_portsOfEdgeOnSide_inr
    (left right : RawIncidence) (edge : right.Edge) (side : Side) :
    (disjointUnion left right).portsOfEdgeOnSide
        (inrEdge left right edge) side =
      (right.portsOfEdgeOnSide edge side).map (inrPort left right) := by
  ext port
  apply disjointUnion_port_cases left right (fun port =>
    (port ∈ (disjointUnion left right).portsOfEdgeOnSide
        (inrEdge left right edge) side) ↔
      port ∈ (right.portsOfEdgeOnSide edge side).map (inrPort left right))
  · intro source
    rw [Finset.mem_map]
    simp [inlPort, inrPort, inlEdge, inrEdge]
  · intro source
    rw [Finset.mem_map' (inrPort left right),
      (disjointUnion left right).mem_portsOfEdgeOnSide,
      right.mem_portsOfEdgeOnSide]
    simp [inrPort, inrEdge]

/-- Bond orientation is inherited componentwise. -/
theorem disjointUnion_bondOrientationWellFormed (left right : RawIncidence)
    (hleft : left.BondOrientationWellFormed)
    (hright : right.BondOrientationWellFormed) :
    (disjointUnion left right).BondOrientationWellFormed where
  bottomPort_card edge hedge := by
    apply disjointUnion_edge_cases left right
        (fun edge => (disjointUnion left right).edgeForm edge = .bond →
          ((disjointUnion left right).portsOfEdgeOnSide edge .bottom).card = 1)
    · intro source hsource
      have hs : left.edgeForm source = .bond := by
        simpa [inlEdge] using hsource
      simpa using hleft.bottomPort_card source hs
    · intro source hsource
      have hs : right.edgeForm source = .bond := by
        simpa [inrEdge] using hsource
      simpa using hright.bottomPort_card source hs
    · exact hedge

  topPort_card edge hedge := by
    apply disjointUnion_edge_cases left right
        (fun edge => (disjointUnion left right).edgeForm edge = .bond →
          ((disjointUnion left right).portsOfEdgeOnSide edge .top).card = 1)
    · intro source hsource
      have hs : left.edgeForm source = .bond := by
        simpa [inlEdge] using hsource
      simpa using hleft.topPort_card source hs
    · intro source hsource
      have hs : right.edgeForm source = .bond := by
        simpa [inrEdge] using hsource
      simpa using hright.topPort_card source hs
    · exact hedge

/-- Left injection on certified bottom ends. -/
def inlBottomEnd (left right : RawIncidence) :
    left.BottomEnd ↪ (disjointUnion left right).BottomEnd where
  toFun edge := ⟨inlEdge left right edge.1,
    disjointUnion_isBottomEnd_inl left right edge.2⟩
  inj' first second h := by
    apply Subtype.ext
    exact (inlEdge left right).injective (congrArg Subtype.val h)

/-- Right injection on certified bottom ends. -/
def inrBottomEnd (left right : RawIncidence) :
    right.BottomEnd ↪ (disjointUnion left right).BottomEnd where
  toFun edge := ⟨inrEdge left right edge.1,
    disjointUnion_isBottomEnd_inr left right edge.2⟩
  inj' first second h := by
    apply Subtype.ext
    exact (inrEdge left right).injective (congrArg Subtype.val h)

/-- Left injection on certified top ends. -/
def inlTopEnd (left right : RawIncidence) :
    left.TopEnd ↪ (disjointUnion left right).TopEnd where
  toFun edge := ⟨inlEdge left right edge.1,
    (disjointUnion_isTopEnd_inl_iff left right edge.1).2 edge.2⟩
  inj' first second h := by
    apply Subtype.ext
    exact (inlEdge left right).injective (congrArg Subtype.val h)

/-- Right injection on certified top ends. -/
def inrTopEnd (left right : RawIncidence) :
    right.TopEnd ↪ (disjointUnion left right).TopEnd where
  toFun edge := ⟨inrEdge left right edge.1,
    (disjointUnion_isTopEnd_inr_iff left right edge.1).2 edge.2⟩
  inj' first second h := by
    apply Subtype.ext
    exact (inrEdge left right).injective (congrArg Subtype.val h)

/-- A left local edge incidence remains the same local incidence in the
union. -/
theorem disjointUnion_edgeAtAtomOnSide_inl (left right : RawIncidence)
    {atom : left.Atom} {side : Side} {edge : left.Edge}
    (h : left.EdgeAtAtomOnSide atom side edge) :
    (disjointUnion left right).EdgeAtAtomOnSide
      (inlAtom left right atom) side (inlEdge left right edge) := by
  rw [(disjointUnion left right).edgeAtAtomOnSide_iff]
  rcases (left.edgeAtAtomOnSide_iff atom side edge).1 h with
    ⟨port, hatom, hside, hedge⟩
  refine ⟨inlPort left right port, ?_, ?_, ?_⟩
  · simpa [inlPort, inlAtom] using congrArg (inlAtom left right) hatom
  · simpa [inlPort] using hside
  · simpa [inlPort, inlEdge] using congrArg (inlEdge left right) hedge

/-- A right local edge incidence remains the same local incidence in the
union. -/
theorem disjointUnion_edgeAtAtomOnSide_inr (left right : RawIncidence)
    {atom : right.Atom} {side : Side} {edge : right.Edge}
    (h : right.EdgeAtAtomOnSide atom side edge) :
    (disjointUnion left right).EdgeAtAtomOnSide
      (inrAtom left right atom) side (inrEdge left right edge) := by
  rw [(disjointUnion left right).edgeAtAtomOnSide_iff]
  rcases (right.edgeAtAtomOnSide_iff atom side edge).1 h with
    ⟨port, hatom, hside, hedge⟩
  refine ⟨inrPort left right port, ?_, ?_, ?_⟩
  · simpa [inrPort, inrAtom] using congrArg (inrAtom left right) hatom
  · simpa [inrPort] using hside
  · simpa [inrPort, inrEdge] using congrArg (inrEdge left right) hedge

/-- Seriality is preserved by the left injection. -/
theorem disjointUnion_serialAt_inl (left right : RawIncidence)
    {atom : left.Atom} {bottom top : left.Edge}
    (h : left.SerialAt atom bottom top) :
    (disjointUnion left right).SerialAt (inlAtom left right atom)
      (inlEdge left right bottom) (inlEdge left right top) :=
  ⟨disjointUnion_edgeAtAtomOnSide_inl left right h.1,
    disjointUnion_edgeAtAtomOnSide_inl left right h.2.1,
    by simpa [inlEdge, inlLine] using congrArg (inlLine left right) h.2.2⟩

/-- Seriality is preserved by the right injection. -/
theorem disjointUnion_serialAt_inr (left right : RawIncidence)
    {atom : right.Atom} {bottom top : right.Edge}
    (h : right.SerialAt atom bottom top) :
    (disjointUnion left right).SerialAt (inrAtom left right atom)
      (inrEdge left right bottom) (inrEdge left right top) :=
  ⟨disjointUnion_edgeAtAtomOnSide_inr left right h.1,
    disjointUnion_edgeAtAtomOnSide_inr left right h.2.1,
    by simpa [inrEdge, inrLine] using congrArg (inrLine left right) h.2.2⟩

/-- Oriented parent bonds are preserved by the left injection. -/
theorem disjointUnion_parentVia_inl (left right : RawIncidence)
    {edge : left.Edge} {parent child : left.Atom}
    (h : left.ParentVia edge parent child) :
    (disjointUnion left right).ParentVia (inlEdge left right edge)
      (inlAtom left right parent) (inlAtom left right child) :=
  ⟨by simpa [inlEdge] using h.1,
    disjointUnion_edgeAtAtomOnSide_inl left right h.2.1,
    disjointUnion_edgeAtAtomOnSide_inl left right h.2.2⟩

/-- Oriented parent bonds are preserved by the right injection. -/
theorem disjointUnion_parentVia_inr (left right : RawIncidence)
    {edge : right.Edge} {parent child : right.Atom}
    (h : right.ParentVia edge parent child) :
    (disjointUnion left right).ParentVia (inrEdge left right edge)
      (inrAtom left right parent) (inrAtom left right child) :=
  ⟨by simpa [inrEdge] using h.1,
    disjointUnion_edgeAtAtomOnSide_inr left right h.2.1,
    disjointUnion_edgeAtAtomOnSide_inr left right h.2.2⟩

/-- Map an oriented traversal through the left carrier injection. -/
def LineTraversal.mapInl (left right : RawIncidence)
    {incoming top : left.Edge} {atom : left.Atom}
    (walk : left.LineTraversal incoming atom top) :
    (disjointUnion left right).LineTraversal (inlEdge left right incoming)
      (inlAtom left right atom) (inlEdge left right top) := by
  induction walk with
  | finish serial =>
      exact .finish (disjointUnion_serialAt_inl left right serial)
  | step serial parentVia rest ih =>
      exact .step (disjointUnion_serialAt_inl left right serial)
        (disjointUnion_parentVia_inl left right parentVia) ih

/-- Map an oriented traversal through the right carrier injection. -/
def LineTraversal.mapInr (left right : RawIncidence)
    {incoming top : right.Edge} {atom : right.Atom}
    (walk : right.LineTraversal incoming atom top) :
    (disjointUnion left right).LineTraversal (inrEdge left right incoming)
      (inrAtom left right atom) (inrEdge left right top) := by
  induction walk with
  | finish serial =>
      exact .finish (disjointUnion_serialAt_inr left right serial)
  | step serial parentVia rest ih =>
      exact .step (disjointUnion_serialAt_inr left right serial)
        (disjointUnion_parentVia_inr left right parentVia) ih

@[simp] theorem LineTraversal.edges_mapInl (left right : RawIncidence)
    {incoming top : left.Edge} {atom : left.Atom}
    (walk : left.LineTraversal incoming atom top) :
    (walk.mapInl left right).edges = walk.edges.map (inlEdge left right) := by
  induction walk with
  | finish => rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      change inlEdge left right incoming :: (rest.mapInl left right).edges =
        inlEdge left right incoming :: rest.edges.map (inlEdge left right)
      rw [ih]

@[simp] theorem LineTraversal.atoms_mapInl (left right : RawIncidence)
    {incoming top : left.Edge} {atom : left.Atom}
    (walk : left.LineTraversal incoming atom top) :
    (walk.mapInl left right).atoms = walk.atoms.map (inlAtom left right) := by
  induction walk with
  | finish => rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      change inlAtom left right child :: (rest.mapInl left right).atoms =
        inlAtom left right child :: rest.atoms.map (inlAtom left right)
      rw [ih]

@[simp] theorem LineTraversal.edges_mapInr (left right : RawIncidence)
    {incoming top : right.Edge} {atom : right.Atom}
    (walk : right.LineTraversal incoming atom top) :
    (walk.mapInr left right).edges = walk.edges.map (inrEdge left right) := by
  induction walk with
  | finish => rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      change inrEdge left right incoming :: (rest.mapInr left right).edges =
        inrEdge left right incoming :: rest.edges.map (inrEdge left right)
      rw [ih]

@[simp] theorem LineTraversal.atoms_mapInr (left right : RawIncidence)
    {incoming top : right.Edge} {atom : right.Atom}
    (walk : right.LineTraversal incoming atom top) :
    (walk.mapInr left right).atoms = walk.atoms.map (inrAtom left right) := by
  induction walk with
  | finish => rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      change inrAtom left right child :: (rest.mapInr left right).atoms =
        inrAtom left right child :: rest.atoms.map (inrAtom left right)
      rw [ih]

/-- The chosen left bottom end agrees with the injected source choice. -/
theorem disjointUnion_bottomEndOf_inl (left right : RawIncidence)
    (hleft : left.LineEndWellFormed)
    (hright : right.LineEndWellFormed) (line : left.Line) :
    (disjointUnionLineEndWellFormed left right hleft hright).bottomEndOf
        (inlLine left right line) =
      inlBottomEnd left right (hleft.bottomEndOf line) := by
  have h := (disjointUnionLineEndWellFormed left right hleft hright)
    |>.bottomEndOf_lineOfEdge
      (inlBottomEnd left right (hleft.bottomEndOf line))
  simpa [inlBottomEnd, inlEdge, inlLine] using h

/-- The chosen right bottom end agrees with the injected source choice. -/
theorem disjointUnion_bottomEndOf_inr (left right : RawIncidence)
    (hleft : left.LineEndWellFormed)
    (hright : right.LineEndWellFormed) (line : right.Line) :
    (disjointUnionLineEndWellFormed left right hleft hright).bottomEndOf
        (inrLine left right line) =
      inrBottomEnd left right (hright.bottomEndOf line) := by
  have h := (disjointUnionLineEndWellFormed left right hleft hright)
    |>.bottomEndOf_lineOfEdge
      (inrBottomEnd left right (hright.bottomEndOf line))
  simpa [inrBottomEnd, inrEdge, inrLine] using h

/-- The chosen left top end agrees with the injected source choice. -/
theorem disjointUnion_topEndOf_inl (left right : RawIncidence)
    (hleft : left.LineEndWellFormed)
    (hright : right.LineEndWellFormed) (line : left.Line) :
    (disjointUnionLineEndWellFormed left right hleft hright).topEndOf
        (inlLine left right line) =
      inlTopEnd left right (hleft.topEndOf line) := by
  have h := (disjointUnionLineEndWellFormed left right hleft hright)
    |>.topEndOf_lineOfEdge (inlTopEnd left right (hleft.topEndOf line))
  simpa [inlTopEnd, inlEdge, inlLine] using h

/-- The chosen right top end agrees with the injected source choice. -/
theorem disjointUnion_topEndOf_inr (left right : RawIncidence)
    (hleft : left.LineEndWellFormed)
    (hright : right.LineEndWellFormed) (line : right.Line) :
    (disjointUnionLineEndWellFormed left right hleft hright).topEndOf
        (inrLine left right line) =
      inrTopEnd left right (hright.topEndOf line) := by
  have h := (disjointUnionLineEndWellFormed left right hleft hright)
    |>.topEndOf_lineOfEdge (inrTopEnd left right (hright.topEndOf line))
  simpa [inrTopEnd, inrEdge, inrLine] using h

/-- The exact oriented path alternative is preserved for a left line. -/
theorem disjointUnion_formsOrientedLinePath_inl (left right : RawIncidence)
    (hleft : left.LinePathWellFormed)
    (hright : right.LinePathWellFormed) (line : left.Line) :
    (disjointUnion left right).FormsOrientedLinePath
      (disjointUnionLineEndWellFormed left right hleft.lineEnds hright.lineEnds)
      (inlLine left right line) := by
  let unionEnds :=
    disjointUnionLineEndWellFormed left right hleft.lineEnds hright.lineEnds
  have hbottom : (unionEnds.bottomEndOf (inlLine left right line)).1 =
      inlEdge left right (hleft.lineEnds.bottomEndOf line).1 := by
    exact congrArg Subtype.val
      (disjointUnion_bottomEndOf_inl left right hleft.lineEnds hright.lineEnds line)
  have htop : (unionEnds.topEndOf (inlLine left right line)).1 =
      inlEdge left right (hleft.lineEnds.topEndOf line).1 := by
    exact congrArg Subtype.val
      (disjointUnion_topEndOf_inl left right hleft.lineEnds hright.lineEnds line)
  change ((disjointUnion left right).edgeForm
        (unionEnds.bottomEndOf (inlLine left right line)).1 = .emptyEnd ∧
      (disjointUnion left right).edgesOfLine (inlLine left right line) =
        {(unionEnds.bottomEndOf (inlLine left right line)).1}) ∨ _
  rcases hleft.formsPath line with hempty | hnonempty
  · exact Or.inl ⟨by simpa [hbottom, inlEdge] using hempty.1,
      by rw [hbottom, disjointUnion_edgesOfLine_inl, hempty.2]; simp⟩
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · simpa [hbottom, inlEdge] using hnonempty.1
    · simpa [htop, inlEdge] using hnonempty.2.1
    · rcases hnonempty.2.2 with
        ⟨startAtom, walk, hedgeNodup, hatomNodup, hedgeSet⟩
      rw [hbottom, htop]
      refine ⟨inlAtom left right startAtom, walk.mapInl left right, ?_, ?_, ?_⟩
      · simpa using hedgeNodup.map (inlEdge left right).injective
      · simpa using hatomNodup.map (inlAtom left right).injective
      · rw [LineTraversal.edges_mapInl,
          listToFinset_map_embedding, disjointUnion_edgesOfLine_inl, hedgeSet]

/-- The exact oriented path alternative is preserved for a right line. -/
theorem disjointUnion_formsOrientedLinePath_inr (left right : RawIncidence)
    (hleft : left.LinePathWellFormed)
    (hright : right.LinePathWellFormed) (line : right.Line) :
    (disjointUnion left right).FormsOrientedLinePath
      (disjointUnionLineEndWellFormed left right hleft.lineEnds hright.lineEnds)
      (inrLine left right line) := by
  let unionEnds :=
    disjointUnionLineEndWellFormed left right hleft.lineEnds hright.lineEnds
  have hbottom : (unionEnds.bottomEndOf (inrLine left right line)).1 =
      inrEdge left right (hright.lineEnds.bottomEndOf line).1 := by
    exact congrArg Subtype.val
      (disjointUnion_bottomEndOf_inr left right hleft.lineEnds hright.lineEnds line)
  have htop : (unionEnds.topEndOf (inrLine left right line)).1 =
      inrEdge left right (hright.lineEnds.topEndOf line).1 := by
    exact congrArg Subtype.val
      (disjointUnion_topEndOf_inr left right hleft.lineEnds hright.lineEnds line)
  change ((disjointUnion left right).edgeForm
        (unionEnds.bottomEndOf (inrLine left right line)).1 = .emptyEnd ∧
      (disjointUnion left right).edgesOfLine (inrLine left right line) =
        {(unionEnds.bottomEndOf (inrLine left right line)).1}) ∨ _
  rcases hright.formsPath line with hempty | hnonempty
  · exact Or.inl ⟨by simpa [hbottom, inrEdge] using hempty.1,
      by rw [hbottom, disjointUnion_edgesOfLine_inr, hempty.2]; simp⟩
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · simpa [hbottom, inrEdge] using hnonempty.1
    · simpa [htop, inrEdge] using hnonempty.2.1
    · rcases hnonempty.2.2 with
        ⟨startAtom, walk, hedgeNodup, hatomNodup, hedgeSet⟩
      rw [hbottom, htop]
      refine ⟨inrAtom left right startAtom, walk.mapInr left right, ?_, ?_, ?_⟩
      · simpa using hedgeNodup.map (inrEdge left right).injective
      · simpa using hatomNodup.map (inrAtom left right).injective
      · rw [LineTraversal.edges_mapInr,
          listToFinset_map_embedding, disjointUnion_edgesOfLine_inr, hedgeSet]

/-- Full particle-line path well-formedness is closed under disjoint union. -/
theorem disjointUnion_linePathWellFormed (left right : RawIncidence)
    (hleft : left.LinePathWellFormed)
    (hright : right.LinePathWellFormed) :
    (disjointUnion left right).LinePathWellFormed where
  bondOrientation := disjointUnion_bondOrientationWellFormed left right
    hleft.bondOrientation hright.bondOrientation
  nonemptyEndArity := disjointUnion_nonemptyEndsHaveOnePort left right
    hleft.nonemptyEndArity hright.nonemptyEndArity
  emptyEndArity := disjointUnion_emptyEndsHaveNoPorts left right
    hleft.emptyEndArity hright.emptyEndArity
  lineEnds := disjointUnionLineEndWellFormed left right
    hleft.lineEnds hright.lineEnds
  formsPath line := by
    apply disjointUnion_line_cases left right
      (fun line => (disjointUnion left right).FormsOrientedLinePath
        (disjointUnionLineEndWellFormed left right
          hleft.lineEnds hright.lineEnds) line)
    · exact disjointUnion_formsOrientedLinePath_inl left right hleft hright
    · exact disjointUnion_formsOrientedLinePath_inr left right hleft hright

/-- A port over a left edge necessarily comes from the left port carrier. -/
theorem exists_eq_inlPort_of_portEdge_eq_inl (left right : RawIncidence)
    {port : (disjointUnion left right).Port} {edge : left.Edge}
    (h : (disjointUnion left right).portEdge port = inlEdge left right edge) :
    ∃ source : left.Port,
      port = inlPort left right source ∧ left.portEdge source = edge := by
  apply disjointUnion_port_cases left right
      (fun port => (disjointUnion left right).portEdge port =
          inlEdge left right edge →
        ∃ source : left.Port,
          port = inlPort left right source ∧ left.portEdge source = edge)
  · intro source hsource
    refine ⟨source, rfl, ?_⟩
    exact (inlEdge left right).injective
      (by simpa [inlPort, inlEdge] using hsource)
  · intro source hsource
    exact False.elim (inlEdge_ne_inrEdge left right edge
      (right.portEdge source)
      (by simpa [inrPort, inlEdge, inrEdge] using hsource.symm))
  · exact h

/-- A port over a right edge necessarily comes from the right port carrier. -/
theorem exists_eq_inrPort_of_portEdge_eq_inr (left right : RawIncidence)
    {port : (disjointUnion left right).Port} {edge : right.Edge}
    (h : (disjointUnion left right).portEdge port = inrEdge left right edge) :
    ∃ source : right.Port,
      port = inrPort left right source ∧ right.portEdge source = edge := by
  apply disjointUnion_port_cases left right
      (fun port => (disjointUnion left right).portEdge port =
          inrEdge left right edge →
        ∃ source : right.Port,
          port = inrPort left right source ∧ right.portEdge source = edge)
  · intro source hsource
    exact False.elim (inlEdge_ne_inrEdge left right (left.portEdge source)
      edge (by
        simp [inlPort, inlEdge, inrEdge] at hsource))
  · intro source hsource
    refine ⟨source, rfl, ?_⟩
    exact (inrEdge left right).injective
      (by simpa [inrPort, inrEdge] using hsource)
  · exact h

/-- Every parent witness in a union belongs wholly to exactly one summand. -/
theorem parent_disjointUnion_cases (left right : RawIncidence)
    {parent child : (disjointUnion left right).Atom}
    (h : (disjointUnion left right).Parent parent child) :
    (∃ leftParent leftChild,
      parent = inlAtom left right leftParent ∧
      child = inlAtom left right leftChild ∧
      left.Parent leftParent leftChild) ∨
    (∃ rightParent rightChild,
      parent = inrAtom left right rightParent ∧
      child = inrAtom left right rightChild ∧
      right.Parent rightParent rightChild) := by
  rcases h with ⟨edge, hedge, hbottom, htop⟩
  apply disjointUnion_edge_cases left right
      (fun edge => (disjointUnion left right).edgeForm edge = .bond →
        (disjointUnion left right).EdgeAtAtomOnSide parent .bottom edge →
        (disjointUnion left right).EdgeAtAtomOnSide child .top edge → _)
  · intro source hform hbottom htop
    rcases ((disjointUnion left right).edgeAtAtomOnSide_iff
      parent .bottom (inlEdge left right source)).1 hbottom with
      ⟨bottomPort, hparent, hbottomSide, hbottomEdge⟩
    rcases exists_eq_inlPort_of_portEdge_eq_inl left right hbottomEdge with
      ⟨sourceBottom, rfl, hsourceBottom⟩
    rcases ((disjointUnion left right).edgeAtAtomOnSide_iff
      child .top (inlEdge left right source)).1 htop with
      ⟨topPort, hchild, htopSide, htopEdge⟩
    rcases exists_eq_inlPort_of_portEdge_eq_inl left right htopEdge with
      ⟨sourceTop, rfl, hsourceTop⟩
    refine Or.inl ⟨left.portAtom sourceBottom, left.portAtom sourceTop,
      ?_, ?_, source, ?_, ?_, ?_⟩
    · simpa [inlPort, inlAtom] using hparent.symm
    · simpa [inlPort, inlAtom] using hchild.symm
    · simpa [inlEdge] using hform
    · rw [left.edgeAtAtomOnSide_iff]
      exact ⟨sourceBottom, rfl,
        by simpa [inlPort] using hbottomSide, hsourceBottom⟩
    · rw [left.edgeAtAtomOnSide_iff]
      exact ⟨sourceTop, rfl, by simpa [inlPort] using htopSide, hsourceTop⟩
  · intro source hform hbottom htop
    rcases ((disjointUnion left right).edgeAtAtomOnSide_iff
      parent .bottom (inrEdge left right source)).1 hbottom with
      ⟨bottomPort, hparent, hbottomSide, hbottomEdge⟩
    rcases exists_eq_inrPort_of_portEdge_eq_inr left right hbottomEdge with
      ⟨sourceBottom, rfl, hsourceBottom⟩
    rcases ((disjointUnion left right).edgeAtAtomOnSide_iff
      child .top (inrEdge left right source)).1 htop with
      ⟨topPort, hchild, htopSide, htopEdge⟩
    rcases exists_eq_inrPort_of_portEdge_eq_inr left right htopEdge with
      ⟨sourceTop, rfl, hsourceTop⟩
    refine Or.inr ⟨right.portAtom sourceBottom, right.portAtom sourceTop,
      ?_, ?_, source, ?_, ?_, ?_⟩
    · simpa [inrPort, inrAtom] using hparent.symm
    · simpa [inrPort, inrAtom] using hchild.symm
    · simpa [inrEdge] using hform
    · rw [right.edgeAtAtomOnSide_iff]
      exact ⟨sourceBottom, rfl,
        by simpa [inrPort] using hbottomSide, hsourceBottom⟩
    · rw [right.edgeAtAtomOnSide_iff]
      exact ⟨sourceTop, rfl, by simpa [inrPort] using htopSide, hsourceTop⟩
  · exact hedge
  · exact hbottom
  · exact htop

/-- Every atom-on-line witness in a union belongs wholly to one summand. -/
theorem atomOnLine_disjointUnion_cases (left right : RawIncidence)
    {atom : (disjointUnion left right).Atom}
    {line : (disjointUnion left right).Line}
    (h : (disjointUnion left right).AtomOnLine atom line) :
    (∃ sourceAtom sourceLine,
      atom = inlAtom left right sourceAtom ∧
      line = inlLine left right sourceLine ∧
      left.AtomOnLine sourceAtom sourceLine) ∨
    (∃ sourceAtom sourceLine,
      atom = inrAtom left right sourceAtom ∧
      line = inrLine left right sourceLine ∧
      right.AtomOnLine sourceAtom sourceLine) := by
  rcases h with ⟨port, hatom, hline⟩
  apply disjointUnion_port_cases left right
      (fun port => (disjointUnion left right).portAtom port = atom →
        (disjointUnion left right).lineOfEdge
          ((disjointUnion left right).portEdge port) = line → _)
  · intro source sourceAtom sourceLine
    refine Or.inl ⟨left.portAtom source, left.lineOfEdge (left.portEdge source),
      ?_, ?_, source, rfl, rfl⟩
    · simpa [inlPort, inlAtom] using sourceAtom.symm
    · simpa [inlPort, inlEdge, inlLine] using sourceLine.symm
  · intro source sourceAtom sourceLine
    refine Or.inr ⟨right.portAtom source, right.lineOfEdge (right.portEdge source),
      ?_, ?_, source, rfl, rfl⟩
    · simpa [inrPort, inrAtom] using sourceAtom.symm
    · simpa [inrPort, inrEdge, inrLine] using sourceLine.symm
  · exact hatom
  · exact hline

/-- A nonempty parent chain in the union remains in one summand, including
all intermediate atoms. -/
theorem parentTransGen_disjointUnion_cases (left right : RawIncidence)
    {first last : (disjointUnion left right).Atom}
    (h : Relation.TransGen (disjointUnion left right).Parent first last) :
    (∃ sourceFirst sourceLast,
      first = inlAtom left right sourceFirst ∧
      last = inlAtom left right sourceLast ∧
      Relation.TransGen left.Parent sourceFirst sourceLast) ∨
    (∃ sourceFirst sourceLast,
      first = inrAtom left right sourceFirst ∧
      last = inrAtom left right sourceLast ∧
      Relation.TransGen right.Parent sourceFirst sourceLast) := by
  induction h using Relation.TransGen.trans_induction_on with
  | single hparent =>
      rcases parent_disjointUnion_cases left right hparent with
        ⟨sourceFirst, sourceLast, hfirst, hlast, hsource⟩ |
        ⟨sourceFirst, sourceLast, hfirst, hlast, hsource⟩
      · exact Or.inl ⟨sourceFirst, sourceLast, hfirst, hlast,
          Relation.TransGen.single hsource⟩
      · exact Or.inr ⟨sourceFirst, sourceLast, hfirst, hlast,
          Relation.TransGen.single hsource⟩
  | trans _ _ hfirst hlast =>
      rcases hfirst with
        ⟨firstSource, middleSource, hfirstEq, hmiddleFirst, hfirstChain⟩ |
        ⟨firstSource, middleSource, hfirstEq, hmiddleFirst, hfirstChain⟩
      · rcases hlast with
          ⟨middleSource', lastSource, hmiddleLast, hlastEq, hlastChain⟩ |
          ⟨middleSource', lastSource, hmiddleLast, hlastEq, hlastChain⟩
        · have hmiddle : middleSource = middleSource' :=
            (inlAtom left right).injective
              (hmiddleFirst.symm.trans hmiddleLast)
          subst middleSource'
          exact Or.inl ⟨firstSource, lastSource, hfirstEq, hlastEq,
            hfirstChain.trans hlastChain⟩
        · exact False.elim (inlAtom_ne_inrAtom left right
            middleSource middleSource'
            (hmiddleFirst.symm.trans hmiddleLast))
      · rcases hlast with
          ⟨middleSource', lastSource, hmiddleLast, hlastEq, hlastChain⟩ |
          ⟨middleSource', lastSource, hmiddleLast, hlastEq, hlastChain⟩
        · exact False.elim (inlAtom_ne_inrAtom left right
            middleSource' middleSource
            (hmiddleLast.symm.trans hmiddleFirst))
        · have hmiddle : middleSource = middleSource' :=
            (inrAtom left right).injective
              (hmiddleFirst.symm.trans hmiddleLast)
          subst middleSource'
          exact Or.inr ⟨firstSource, lastSource, hfirstEq, hlastEq,
            hfirstChain.trans hlastChain⟩

/-- Parent acyclicity is closed under the finite-carrier disjoint union. -/
theorem disjointUnion_parentAcyclic (left right : RawIncidence)
    (hleft : left.ParentAcyclic) (hright : right.ParentAcyclic) :
    (disjointUnion left right).ParentAcyclic := by
  intro atom hcycle
  rcases parentTransGen_disjointUnion_cases left right hcycle with
    ⟨sourceFirst, sourceLast, hfirst, hlast, hsource⟩ |
    ⟨sourceFirst, sourceLast, hfirst, hlast, hsource⟩
  · have hsources : sourceFirst = sourceLast :=
      (inlAtom left right).injective (hfirst.symm.trans hlast)
    subst sourceLast
    exact hleft sourceFirst hsource
  · have hsources : sourceFirst = sourceLast :=
      (inrAtom left right).injective (hfirst.symm.trans hlast)
    subst sourceLast
    exact hright sourceFirst hsource

end RawIncidence

namespace MoleculeData

/-- Layer data on a disjoint union, when the two physical bounds agree. -/
def disjointUnionLayers (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) :
    LayerData (RawIncidence.disjointUnion left.incidence right.incidence) where
  bounds := left.layers.bounds
  atomLayer atom :=
    match (RawIncidence.disjointUnionAtomEquiv
      left.incidence right.incidence).symm atom with
    | .inl source => left.layers.atomLayer source
    | .inr source => AtomLayer.cast bounds_eq.symm (right.layers.atomLayer source)
  startLayer line :=
    match (RawIncidence.disjointUnionLineEquiv
      left.incidence right.incidence).symm line with
    | .inl source => left.layers.startLayer source
    | .inr source => AtomLayer.cast bounds_eq.symm (right.layers.startLayer source)
  finishLayer line :=
    match (RawIncidence.disjointUnionLineEquiv
      left.incidence right.incidence).symm line with
    | .inl source => left.layers.finishLayer source
    | .inr source => FinishLayer.cast bounds_eq.symm (right.layers.finishLayer source)

@[simp] theorem disjointUnionLayers_bounds (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) :
    (disjointUnionLayers left right bounds_eq).bounds = left.layers.bounds :=
  rfl

@[simp] theorem disjointUnionLayers_atomLayer_inl (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (atom : left.incidence.Atom) :
    (disjointUnionLayers left right bounds_eq).atomLayer
        (RawIncidence.inlAtom left.incidence right.incidence atom) =
      left.layers.atomLayer atom := by
  simp [disjointUnionLayers, RawIncidence.inlAtom]

@[simp] theorem disjointUnionLayers_atomLayer_inr (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (atom : right.incidence.Atom) :
    (disjointUnionLayers left right bounds_eq).atomLayer
        (RawIncidence.inrAtom left.incidence right.incidence atom) =
      AtomLayer.cast bounds_eq.symm (right.layers.atomLayer atom) := by
  simp [disjointUnionLayers, RawIncidence.inrAtom]

@[simp] theorem disjointUnionLayers_startLayer_inl (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (line : left.incidence.Line) :
    (disjointUnionLayers left right bounds_eq).startLayer
        (RawIncidence.inlLine left.incidence right.incidence line) =
      left.layers.startLayer line := by
  simp [disjointUnionLayers, RawIncidence.inlLine]

@[simp] theorem disjointUnionLayers_startLayer_inr (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (line : right.incidence.Line) :
    (disjointUnionLayers left right bounds_eq).startLayer
        (RawIncidence.inrLine left.incidence right.incidence line) =
      AtomLayer.cast bounds_eq.symm (right.layers.startLayer line) := by
  simp [disjointUnionLayers, RawIncidence.inrLine]

@[simp] theorem disjointUnionLayers_finishLayer_inl (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (line : left.incidence.Line) :
    (disjointUnionLayers left right bounds_eq).finishLayer
        (RawIncidence.inlLine left.incidence right.incidence line) =
      left.layers.finishLayer line := by
  simp [disjointUnionLayers, RawIncidence.inlLine]

@[simp] theorem disjointUnionLayers_finishLayer_inr (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (line : right.incidence.Line) :
    (disjointUnionLayers left right bounds_eq).finishLayer
        (RawIncidence.inrLine left.incidence right.incidence line) =
      FinishLayer.cast bounds_eq.symm (right.layers.finishLayer line) := by
  simp [disjointUnionLayers, RawIncidence.inrLine]

/-- Compatible well-formed layer assignments remain well formed on the
finite-carrier disjoint union. -/
theorem disjointUnionLayers_wellFormed (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.layers.WellFormed)
    (hright : right.layers.WellFormed) :
    (disjointUnionLayers left right bounds_eq).WellFormed where
  parentLayersMonotone := by
    intro parent child hparent
    rcases RawIncidence.parent_disjointUnion_cases
      left.incidence right.incidence hparent with
      ⟨sourceParent, sourceChild, rfl, rfl, hsource⟩ |
      ⟨sourceParent, sourceChild, rfl, rfl, hsource⟩
    · simpa using hleft.parentLayersMonotone hsource
    · have hmono := hright.parentLayersMonotone hsource
      simpa using hmono
  atomsWithinLifespans := by
    intro atom line hatom
    rcases RawIncidence.atomOnLine_disjointUnion_cases
      left.incidence right.incidence hatom with
      ⟨sourceAtom, sourceLine, rfl, rfl, hsource⟩ |
      ⟨sourceAtom, sourceLine, rfl, rfl, hsource⟩
    · simpa using hleft.atomsWithinLifespans hsource
    · have hspan := hright.atomsWithinLifespans hsource
      constructor
      · simpa using hspan.1
      · simpa [disjointUnionLayers, RawIncidence.inrLine,
          RawIncidence.inrAtom] using
          ((FinishLayer.contains_cast bounds_eq.symm
            (right.layers.finishLayer sourceLine)
            (right.layers.atomLayer sourceAtom)).2 hspan.2)

/-- Initial-link endpoint data on the finite disjoint union. -/
def disjointUnionLinks (left right : MoleculeData) :
    InitialLinkData
      (RawIncidence.disjointUnion left.incidence right.incidence) where
  linkEnds link :=
    match (RawIncidence.disjointUnionLinkEquiv
      left.incidence right.incidence).symm link with
    | .inl source => Sym2.map
        (RawIncidence.inlBottomEnd left.incidence right.incidence)
        (left.links.linkEnds source)
    | .inr source => Sym2.map
        (RawIncidence.inrBottomEnd left.incidence right.incidence)
        (right.links.linkEnds source)

@[simp] theorem disjointUnionLinks_linkEnds_inl (left right : MoleculeData)
    (link : left.incidence.Link) :
    (disjointUnionLinks left right).linkEnds
        (RawIncidence.inlLink left.incidence right.incidence link) =
      Sym2.map (RawIncidence.inlBottomEnd left.incidence right.incidence)
        (left.links.linkEnds link) := by
  simp [disjointUnionLinks, RawIncidence.inlLink]

@[simp] theorem disjointUnionLinks_linkEnds_inr (left right : MoleculeData)
    (link : right.incidence.Link) :
    (disjointUnionLinks left right).linkEnds
        (RawIncidence.inrLink left.incidence right.incidence link) =
      Sym2.map (RawIncidence.inrBottomEnd left.incidence right.incidence)
        (right.links.linkEnds link) := by
  simp [disjointUnionLinks, RawIncidence.inrLink]

theorem inlBottomEnd_ne_inrBottomEnd (left right : RawIncidence)
    (leftEnd : left.BottomEnd) (rightEnd : right.BottomEnd) :
    RawIncidence.inlBottomEnd left right leftEnd ≠
      RawIncidence.inrBottomEnd left right rightEnd := by
  intro h
  exact RawIncidence.inlEdge_ne_inrEdge left right leftEnd.1 rightEnd.1
    (congrArg Subtype.val h)

/-- The two initial-link presentations remain jointly injective. -/
theorem disjointUnionLinks_linkEnds_injective (left right : MoleculeData)
    (hleft : Function.Injective left.links.linkEnds)
    (hright : Function.Injective right.links.linkEnds) :
    Function.Injective (disjointUnionLinks left right).linkEnds := by
  intro first second hends
  apply RawIncidence.disjointUnion_link_cases left.incidence right.incidence
      (fun first => ∀ second,
        (disjointUnionLinks left right).linkEnds first =
          (disjointUnionLinks left right).linkEnds second → first = second)
  · intro firstSource second
    apply RawIncidence.disjointUnion_link_cases left.incidence right.incidence
        (fun second => (disjointUnionLinks left right).linkEnds
            (RawIncidence.inlLink left.incidence right.incidence firstSource) =
          (disjointUnionLinks left right).linkEnds second →
          RawIncidence.inlLink left.incidence right.incidence firstSource = second)
    · intro secondSource hsource
      have hmapped :
          Sym2.map (RawIncidence.inlBottomEnd left.incidence right.incidence)
              (left.links.linkEnds firstSource) =
            Sym2.map (RawIncidence.inlBottomEnd left.incidence right.incidence)
              (left.links.linkEnds secondSource) := by
        simpa only [disjointUnionLinks_linkEnds_inl] using hsource
      exact congrArg (RawIncidence.inlLink left.incidence right.incidence)
        (hleft (sym2Map_injective
          (RawIncidence.inlBottomEnd left.incidence right.incidence).injective
          hmapped))
    · intro secondSource hsource
      have hmapped :
          Sym2.map (RawIncidence.inlBottomEnd left.incidence right.incidence)
              (left.links.linkEnds firstSource) =
            Sym2.map (RawIncidence.inrBottomEnd left.incidence right.incidence)
              (right.links.linkEnds secondSource) := by
        simpa only [disjointUnionLinks_linkEnds_inl,
          disjointUnionLinks_linkEnds_inr] using hsource
      exact False.elim (sym2Map_ne_of_cross_ne
        (inlBottomEnd_ne_inrBottomEnd left.incidence right.incidence)
        (left.links.linkEnds firstSource)
        (right.links.linkEnds secondSource) hmapped)
  · intro firstSource second
    apply RawIncidence.disjointUnion_link_cases left.incidence right.incidence
        (fun second => (disjointUnionLinks left right).linkEnds
            (RawIncidence.inrLink left.incidence right.incidence firstSource) =
          (disjointUnionLinks left right).linkEnds second →
          RawIncidence.inrLink left.incidence right.incidence firstSource = second)
    · intro secondSource hsource
      have hmapped :
          Sym2.map (RawIncidence.inlBottomEnd left.incidence right.incidence)
              (left.links.linkEnds secondSource) =
            Sym2.map (RawIncidence.inrBottomEnd left.incidence right.incidence)
              (right.links.linkEnds firstSource) := by
        simpa only [disjointUnionLinks_linkEnds_inl,
          disjointUnionLinks_linkEnds_inr] using hsource.symm
      exact False.elim (sym2Map_ne_of_cross_ne
        (inlBottomEnd_ne_inrBottomEnd left.incidence right.incidence)
        (left.links.linkEnds secondSource)
        (right.links.linkEnds firstSource) hmapped)
    · intro secondSource hsource
      have hmapped :
          Sym2.map (RawIncidence.inrBottomEnd left.incidence right.incidence)
              (right.links.linkEnds firstSource) =
            Sym2.map (RawIncidence.inrBottomEnd left.incidence right.incidence)
              (right.links.linkEnds secondSource) := by
        simpa only [disjointUnionLinks_linkEnds_inr] using hsource
      exact congrArg (RawIncidence.inrLink left.incidence right.incidence)
        (hright (sym2Map_injective
          (RawIncidence.inrBottomEnd left.incidence right.incidence).injective
          hmapped))
  · exact hends

@[simp] theorem disjointUnionLayers_startLayerOfBottomEnd_inl
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (endEdge : left.incidence.BottomEnd) :
    (disjointUnionLayers left right bounds_eq).startLayerOfBottomEnd
        (RawIncidence.inlBottomEnd left.incidence right.incidence endEdge) =
      left.layers.startLayerOfBottomEnd endEdge := by
  simp [LayerData.startLayerOfBottomEnd, RawIncidence.inlBottomEnd,
    RawIncidence.inlEdge, RawIncidence.inlLine, disjointUnionLayers]

@[simp] theorem disjointUnionLayers_startLayerOfBottomEnd_inr
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (endEdge : right.incidence.BottomEnd) :
    (disjointUnionLayers left right bounds_eq).startLayerOfBottomEnd
        (RawIncidence.inrBottomEnd left.incidence right.incidence endEdge) =
      AtomLayer.cast bounds_eq.symm
        (right.layers.startLayerOfBottomEnd endEdge) := by
  simp [LayerData.startLayerOfBottomEnd, RawIncidence.inrBottomEnd,
    RawIncidence.inrEdge, RawIncidence.inrLine, disjointUnionLayers]

/-- Well-formed initial links are closed under disjoint union when the layer
bounds agree. -/
theorem disjointUnionLinks_wellFormed (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.links.WellFormed left.layers)
    (hright : right.links.WellFormed right.layers) :
    (disjointUnionLinks left right).WellFormed
      (disjointUnionLayers left right bounds_eq) where
  linkEnds_injective := disjointUnionLinks_linkEnds_injective left right
    hleft.linkEnds_injective hright.linkEnds_injective
  ellLo_eq_one := by
    intro link
    apply RawIncidence.disjointUnion_link_cases left.incidence right.incidence
        (fun _ => left.layers.bounds.ellLo = 1)
    · exact hleft.ellLo_eq_one
    · intro source
      have hsource := hright.ellLo_eq_one source
      simpa [bounds_eq] using hsource
    · exact link
  endpoints_start_at_one := by
    intro link endEdge hend
    apply RawIncidence.disjointUnion_link_cases left.incidence right.incidence
        (fun link => (disjointUnionLinks left right).EndIncident link endEdge →
          InitialLinkData.BottomEndStartsAtOne
            (disjointUnionLayers left right bounds_eq) endEdge)
    · intro source hsource
      rw [InitialLinkData.EndIncident, disjointUnionLinks_linkEnds_inl,
        Sym2.mem_map] at hsource
      rcases hsource with ⟨sourceEnd, hmem, rfl⟩
      simpa [InitialLinkData.BottomEndStartsAtOne] using
        hleft.endpoints_start_at_one source sourceEnd hmem
    · intro source hsource
      rw [InitialLinkData.EndIncident, disjointUnionLinks_linkEnds_inr,
        Sym2.mem_map] at hsource
      rcases hsource with ⟨sourceEnd, hmem, rfl⟩
      simpa [InitialLinkData.BottomEndStartsAtOne] using
        hright.endpoints_start_at_one source sourceEnd hmem
    · exact hend

/-- The complete dependent molecule data underlying a disjoint union. -/
def disjointUnionData (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) : MoleculeData where
  incidence := RawIncidence.disjointUnion left.incidence right.incidence
  layers := disjointUnionLayers left right bounds_eq
  links := disjointUnionLinks left right

/-- Full molecule well-formedness is closed under the exact disjoint-union
construction. -/
theorem disjointUnionData_wellFormed (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    (disjointUnionData left right bounds_eq).WellFormed where
  linePathWellFormed := RawIncidence.disjointUnion_linePathWellFormed
    left.incidence right.incidence hleft.linePathWellFormed
      hright.linePathWellFormed
  atomsHaveTwoTopPorts := RawIncidence.disjointUnion_atomsHaveTwoTopPorts
    left.incidence right.incidence hleft.atomsHaveTwoTopPorts
      hright.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts :=
    RawIncidence.disjointUnion_atomsHaveTwoBottomPorts
      left.incidence right.incidence hleft.atomsHaveTwoBottomPorts
        hright.atomsHaveTwoBottomPorts
  parentAcyclic := RawIncidence.disjointUnion_parentAcyclic
    left.incidence right.incidence hleft.parentAcyclic hright.parentAcyclic
  layerWellFormed := disjointUnionLayers_wellFormed left right bounds_eq
    hleft.layerWellFormed hright.layerWellFormed
  initialLinkWellFormed := disjointUnionLinks_wellFormed left right bounds_eq
    hleft.initialLinkWellFormed hright.initialLinkWellFormed

end MoleculeData

namespace LabeledMolecule

/-- The exact line-labeling coproduct.  Disjointness of the two finite label
images is precisely the condition needed for injectivity across summands. -/
def disjointUnionLabeling (left right : LabeledMolecule)
    (hdisjoint : Disjoint left.labels.labelSet right.labels.labelSet) :
    LineLabeling
      (RawIncidence.disjointUnion left.data.incidence right.data.incidence) ℕ where
  toEmbedding :=
    ⟨fun line =>
      match (RawIncidence.disjointUnionLineEquiv
        left.data.incidence right.data.incidence).symm line with
      | .inl source => left.labels source
      | .inr source => right.labels source,
    by
      intro first second hlabels
      obtain ⟨firstSource, rfl⟩ :=
        (RawIncidence.disjointUnionLineEquiv
          left.data.incidence right.data.incidence).surjective first
      obtain ⟨secondSource, rfl⟩ :=
        (RawIncidence.disjointUnionLineEquiv
          left.data.incidence right.data.incidence).surjective second
      cases firstSource with
      | inl firstLine =>
          cases secondSource with
          | inl secondLine =>
              exact congrArg (RawIncidence.disjointUnionLineEquiv
                left.data.incidence right.data.incidence)
                (congrArg Sum.inl
                  (left.labels.injective (by simpa using hlabels)))
          | inr secondLine =>
              have hlabel : left.labels firstLine = right.labels secondLine := by
                simpa using hlabels
              have hleftMem : left.labels firstLine ∈ left.labels.labelSet :=
                (left.labels.mem_labelSet _).2 ⟨firstLine, rfl⟩
              have hrightMem : left.labels firstLine ∈ right.labels.labelSet :=
                (right.labels.mem_labelSet _).2 ⟨secondLine, hlabel.symm⟩
              exact False.elim (Finset.disjoint_left.mp hdisjoint
                hleftMem hrightMem)
      | inr firstLine =>
          cases secondSource with
          | inl secondLine =>
              have hlabel : right.labels firstLine = left.labels secondLine := by
                simpa using hlabels
              have hleftMem : right.labels firstLine ∈ left.labels.labelSet :=
                (left.labels.mem_labelSet _).2 ⟨secondLine, hlabel.symm⟩
              have hrightMem : right.labels firstLine ∈ right.labels.labelSet :=
                (right.labels.mem_labelSet _).2 ⟨firstLine, rfl⟩
              exact False.elim (Finset.disjoint_left.mp hdisjoint
                hleftMem hrightMem)
          | inr secondLine =>
              exact congrArg (RawIncidence.disjointUnionLineEquiv
                left.data.incidence right.data.incidence)
                (congrArg Sum.inr
                  (right.labels.injective (by simpa using hlabels)))⟩

@[simp] theorem disjointUnionLabeling_inl (left right : LabeledMolecule)
    (hdisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (line : left.data.incidence.Line) :
    disjointUnionLabeling left right hdisjoint
        (RawIncidence.inlLine left.data.incidence right.data.incidence line) =
      left.labels line := by
  simp [disjointUnionLabeling, RawIncidence.inlLine]

@[simp] theorem disjointUnionLabeling_inr (left right : LabeledMolecule)
    (hdisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (line : right.data.incidence.Line) :
    disjointUnionLabeling left right hdisjoint
        (RawIncidence.inrLine left.data.incidence right.data.incidence line) =
      right.labels line := by
  simp [disjointUnionLabeling, RawIncidence.inrLine]

/-- The label image of the coproduct is exactly the union of the two source
label images. -/
theorem disjointUnionLabeling_labelSet (left right : LabeledMolecule)
    (hdisjoint : Disjoint left.labels.labelSet right.labels.labelSet) :
    (disjointUnionLabeling left right hdisjoint).labelSet =
      left.labels.labelSet ∪ right.labels.labelSet := by
  ext label
  simp only [LineLabeling.mem_labelSet, Finset.mem_union]
  constructor
  · rintro ⟨line, rfl⟩
    obtain ⟨source, rfl⟩ :=
      (RawIncidence.disjointUnionLineEquiv
        left.data.incidence right.data.incidence).surjective line
    cases source with
    | inl source => exact Or.inl ⟨source, by simp [disjointUnionLabeling]⟩
    | inr source => exact Or.inr ⟨source, by simp [disjointUnionLabeling]⟩
  · rintro (hleft | hright)
    · rcases hleft with ⟨line, rfl⟩
      exact ⟨RawIncidence.inlLine left.data.incidence right.data.incidence line,
        by simp⟩
    · rcases hright with ⟨line, rfl⟩
      exact ⟨RawIncidence.inrLine left.data.incidence right.data.incidence line,
        by simp⟩

/-- The well-formed labeled disjoint union with canonical additive carrier
names. -/
abbrev disjointUnion (left right : LabeledMolecule)
    (bounds_eq : left.data.layers.bounds = right.data.layers.bounds)
    (hdisjoint : Disjoint left.labels.labelSet right.labels.labelSet) :
    LabeledMolecule where
  data := MoleculeData.disjointUnionData left.data right.data bounds_eq
  wellFormed := MoleculeData.disjointUnionData_wellFormed
    left.data right.data bounds_eq left.wellFormed right.wellFormed
  labels := disjointUnionLabeling left right hdisjoint

@[simp] theorem disjointUnion_data (left right : LabeledMolecule)
    (bounds_eq : left.data.layers.bounds = right.data.layers.bounds)
    (hdisjoint : Disjoint left.labels.labelSet right.labels.labelSet) :
    (disjointUnion left right bounds_eq hdisjoint).data =
      MoleculeData.disjointUnionData left.data right.data bounds_eq :=
  rfl

@[simp] theorem disjointUnion_label_inl (left right : LabeledMolecule)
    (bounds_eq : left.data.layers.bounds = right.data.layers.bounds)
    (hdisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (line : left.data.incidence.Line) :
    (disjointUnion left right bounds_eq hdisjoint).labels
        (RawIncidence.inlLine left.data.incidence right.data.incidence line) =
      left.labels line := by
  exact disjointUnionLabeling_inl left right hdisjoint line

@[simp] theorem disjointUnion_label_inr (left right : LabeledMolecule)
    (bounds_eq : left.data.layers.bounds = right.data.layers.bounds)
    (hdisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (line : right.data.incidence.Line) :
    (disjointUnion left right bounds_eq hdisjoint).labels
        (RawIncidence.inrLine left.data.incidence right.data.incidence line) =
      right.labels line := by
  exact disjointUnionLabeling_inr left right hdisjoint line

@[simp] theorem disjointUnion_labelSet (left right : LabeledMolecule)
    (bounds_eq : left.data.layers.bounds = right.data.layers.bounds)
    (hdisjoint : Disjoint left.labels.labelSet right.labels.labelSet) :
    (disjointUnion left right bounds_eq hdisjoint).labels.labelSet =
      left.labels.labelSet ∪ right.labels.labelSet :=
  disjointUnionLabeling_labelSet left right hdisjoint

end LabeledMolecule

end

end Boltzmann.Molecule
