module

public import Boltzmann.Molecule.Cutting.Remark105
public import Boltzmann.Molecule.Cutting.SegmentLinear
public import Boltzmann.Molecule.DeletedClusterGraphComponents

/-!
# Choice 2 on one layer: segments along a particle line (cc, P12.11)

Locked arXiv:2408.07818v3, Definition 8.3(2) and the proof of Proposition
12.5, Choice 2 (printed pp. 68-69 and 133-134): when the earlier clusters are
cut, the joining O-atom `p_j` keeps exactly one fixed end, because its
ov-segment along the earlier cluster meets an atom already cut.

The layers of a molecule are convex along every particle line (Remark 10.5,
Definition 3.1(5c)), but an ov-segment of a layer atom may leave the layer.
This module proves the fact the Choice 2 degree count needs in a molecule with
several layers:

* `serial_chain_head_split`, `serial_chain_tail_split`: a serial chain along
  a line splits at its first (last) C-atom;
* `segment_meets`: the maximal ov-segment through a bottom edge of a layer
  O-atom `o` contains, for every other atom `y` of the same layer on the same
  line, either `y` itself or a C-atom of that layer on that line.

Nonclaims: no cluster, state, degree, run, good or Four statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

namespace C12ChoiceTwo

/-- A serial chain along a line splits at its first C-atom. -/
theorem serial_chain_head_split (M : RawIncidence) {e f : M.Edge}
    (chain : Relation.ReflTransGen M.SerialNext e f) :
    Relation.ReflTransGen M.OSerialNext e f ∨
      ∃ (z : M.Atom) (g h : M.Edge), Relation.ReflTransGen M.OSerialNext e g ∧
        M.SerialAt z g h ∧ M.atomKind z = .C ∧ Relation.ReflTransGen M.SerialNext h f := by
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | head step rest ih =>
      obtain ⟨x, serial⟩ := step
      cases kind : M.atomKind x with
      | C => exact Or.inr ⟨x, _, _, Relation.ReflTransGen.refl, serial, kind, rest⟩
      | O =>
          rcases ih with allO | ⟨z, g, h, pre, serialZ, kindZ, post⟩
          · exact Or.inl (Relation.ReflTransGen.head ⟨x, kind, serial⟩ allO)
          · exact Or.inr ⟨z, g, h, Relation.ReflTransGen.head ⟨x, kind, serial⟩ pre, serialZ,
              kindZ, post⟩

/-- A serial chain along a line splits at its last C-atom. -/
theorem serial_chain_tail_split (M : RawIncidence) {e f : M.Edge}
    (chain : Relation.ReflTransGen M.SerialNext e f) :
    Relation.ReflTransGen M.OSerialNext e f ∨
      ∃ (z : M.Atom) (g h : M.Edge), Relation.ReflTransGen M.SerialNext e g ∧
        M.SerialAt z g h ∧ M.atomKind z = .C ∧ Relation.ReflTransGen M.OSerialNext h f := by
  induction chain with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail rest step ih =>
      obtain ⟨x, serial⟩ := step
      cases kind : M.atomKind x with
      | C => exact Or.inr ⟨x, _, _, rest, serial, kind, Relation.ReflTransGen.refl⟩
      | O =>
          rcases ih with allO | ⟨z, g, h, pre, serialZ, kindZ, post⟩
          · exact Or.inl (allO.tail ⟨x, kind, serial⟩)
          · exact Or.inr ⟨z, g, h, pre, serialZ, kindZ, post.tail ⟨x, kind, serial⟩⟩

/-- An O-serial chain stays in one maximal ov-segment. -/
theorem sameSegment_of_oSerial (M : RawIncidence) {e f : M.Edge}
    (chain : Relation.ReflTransGen M.OSerialNext e f) : M.SameMaximalOvSegment e f :=
  Relation.ReflTransGen.mono (fun _ _ step => Or.inl step) _ _ chain

/-- An O-serial chain is a serial chain. -/
theorem serial_of_oSerial (M : RawIncidence) {e f : M.Edge}
    (chain : Relation.ReflTransGen M.OSerialNext e f) : Relation.ReflTransGen M.SerialNext e f :=
  Relation.ReflTransGen.mono (r := M.OSerialNext) (p := M.SerialNext)
    (fun _ _ step => ⟨step.choose, step.choose_spec.2⟩) _ _ chain

/-- The serial successor of an edge is unique. -/
theorem serialNext_eq_of_serialAt (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {x : M.Atom} {e e' f : M.Edge} (serial : M.SerialAt x e e') (next : M.SerialNext e f) :
    f = e' := by
  obtain ⟨y, serialY⟩ := next
  have same : y = x := hpath.eq_atom_of_edgeAtAtomOnSide serialY.1 serial.1
  subst same
  exact (M.serialAt_unique_of_same_line hpath serialY serial rfl).2

/-- A strict successor of an edge is reached from its serial successor. -/
theorem reflTransGen_of_edgePrecedes_serialAt (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {x : M.Atom} {e e' f : M.Edge} (serial : M.SerialAt x e e') (prec : M.EdgePrecedes e f) :
    Relation.ReflTransGen M.SerialNext e' f := by
  obtain ⟨b, first, rest⟩ := Relation.TransGen.head'_iff.mp prec
  rw [serialNext_eq_of_serialAt M hpath serial first] at rest
  exact rest

/-- An atom incident to an edge of a maximal ov-segment lies on it. -/
theorem mem_segmentAtoms_of_edgeAt (M : RawIncidence) {e f : M.Edge} {y : M.Atom} {side : Side}
    (same : M.SameMaximalOvSegment e f) (incident : M.EdgeAtAtomOnSide y side f) :
    y ∈ M.segmentAtoms e := by
  obtain ⟨port, owner, _, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp incident
  rw [← owner]
  apply M.portAtom_mem_segmentAtoms_of_sameMaximalOvSegment
  rw [edge]
  exact same

/-- An atom incident to an edge lies on the line of that edge. -/
theorem atomOnLine_of_edgeAt (M : RawIncidence) {f : M.Edge} {y : M.Atom} {side : Side}
    (incident : M.EdgeAtAtomOnSide y side f) : M.AtomOnLine y (M.lineOfEdge f) := by
  obtain ⟨port, owner, _, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp incident
  exact ⟨port, owner, by rw [edge]⟩

/-- Every atom on a line has a serial passage along it. -/
theorem exists_serialAt_of_atomOnLine (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {y : M.Atom} {line : M.Line} (on : M.AtomOnLine y line) :
    ∃ lower upper : M.Edge, M.SerialAt y lower upper ∧ M.lineOfEdge lower = line := by
  obtain ⟨port, owner, portLine⟩ := on
  have incidence : M.EdgeAtAtomOnSide y (M.portSide port) (M.portEdge port) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, owner, rfl, rfl⟩
  obtain ⟨lower, upper, serial, where_⟩ := hpath.exists_serialAt_of_incidence incidence
  refine ⟨lower, upper, serial, ?_⟩
  rcases where_ with w | w
  · rw [← w]; exact portLine
  · rw [serial.2.2, ← w]; exact portLine

/-- **The ov-segment of a layer O-atom along a line.**  It contains every other
atom `y` of the same layer on the same line, unless a C-atom of that layer on
that line lies between them, in which case it contains such a C-atom. -/
theorem segment_meets (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) {o y : data.incidence.Atom}
    (oLayer : data.layers.atomLayer o = layer) (yLayer : data.layers.atomLayer y = layer)
    (different : o ≠ y) (oKind : data.incidence.atomKind o = .O)
    {eb et : data.incidence.Edge} (serialO : data.incidence.SerialAt o eb et)
    (yOn : data.incidence.AtomOnLine y (data.incidence.lineOfEdge eb)) :
    ∃ z ∈ data.incidence.segmentAtoms eb, data.layers.atomLayer z = layer ∧
      data.incidence.AtomOnLine z (data.incidence.lineOfEdge eb) ∧
        (z = y ∨ data.incidence.atomKind z = .C) := by
  let M := data.incidence
  have hpath := wf.linePathWellFormed
  have convex := r105LineConvex_atomsAt hpath wf.parentLayersMonotone layer
  have oIn : o ∈ data.layers.atomsAt layer := (data.layers.mem_atomsAt layer o).mpr oLayer
  have yIn : y ∈ data.layers.atomsAt layer := (data.layers.mem_atomsAt layer y).mpr yLayer
  obtain ⟨yb, yt, serialY, ybLine⟩ := exists_serialAt_of_atomOnLine M hpath yOn
  have ebet : M.OSerialNext eb et := ⟨o, oKind, serialO⟩
  have distinct : eb ≠ yb := by
    intro equal
    apply different
    exact hpath.eq_atom_of_edgeAtAtomOnSide serialO.1 (equal ▸ serialY.1)
  rcases hpath.edgePrecedes_total_of_same_line ybLine.symm distinct with above | below
  · -- `y` lies above `o`: follow the line upward from the top edge of `o`.
    have chain := reflTransGen_of_edgePrecedes_serialAt M hpath serialO above
    rcases serial_chain_head_split M chain with allO | ⟨z, g, h, pre, serialZ, kindZ, post⟩
    · refine ⟨y, ?_, yLayer, ybLine ▸ atomOnLine_of_edgeAt M serialY.1, Or.inl rfl⟩
      exact mem_segmentAtoms_of_edgeAt M
        (sameSegment_of_oSerial M (Relation.ReflTransGen.head ebet allO)) serialY.1
    · have same : M.SameMaximalOvSegment eb g :=
        sameSegment_of_oSerial M (Relation.ReflTransGen.head ebet pre)
      have prec₁ : M.EdgePrecedes eb g :=
        Relation.TransGen.head' ⟨o, serialO⟩ (serial_of_oSerial M pre)
      have prec₂ : M.EdgePrecedes g yb := Relation.TransGen.head' ⟨z, serialZ⟩ post
      have between : M.R105Between (M.lineOfEdge eb) o z y :=
        ⟨eb, g, yb, rfl, ⟨et, serialO⟩, ⟨h, serialZ⟩, ⟨yt, serialY⟩, prec₁, prec₂⟩
      have zIn := convex _ o z y oIn yIn between
      refine ⟨z, mem_segmentAtoms_of_edgeAt M same serialZ.1,
        (data.layers.mem_atomsAt layer z).mp zIn, ?_, Or.inr kindZ⟩
      rw [M.lineOfEdge_eq_of_edgePrecedes prec₁]
      exact atomOnLine_of_edgeAt M serialZ.1
  · -- `y` lies below `o`: follow the line upward from the top edge of `y`.
    have chain := reflTransGen_of_edgePrecedes_serialAt M hpath serialY below
    rcases serial_chain_tail_split M chain with allO | ⟨z, g, h, pre, serialZ, kindZ, post⟩
    · refine ⟨y, ?_, yLayer, ybLine ▸ atomOnLine_of_edgeAt M serialY.1, Or.inl rfl⟩
      exact mem_segmentAtoms_of_edgeAt M
        (M.sameMaximalOvSegment_symm (sameSegment_of_oSerial M allO)) serialY.2.1
    · have same : M.SameMaximalOvSegment eb h :=
        M.sameMaximalOvSegment_symm (sameSegment_of_oSerial M post)
      have prec₁ : M.EdgePrecedes yb g := Relation.TransGen.head' ⟨y, serialY⟩ pre
      have prec₂ : M.EdgePrecedes g eb :=
        Relation.TransGen.head' ⟨z, serialZ⟩ (serial_of_oSerial M post)
      have between : M.R105Between (M.lineOfEdge eb) y z o :=
        ⟨yb, g, eb, ybLine, ⟨yt, serialY⟩, ⟨h, serialZ⟩, ⟨et, serialO⟩, prec₁, prec₂⟩
      have zIn := convex _ y z o yIn oIn between
      refine ⟨z, mem_segmentAtoms_of_edgeAt M same serialZ.2.1,
        (data.layers.mem_atomsAt layer z).mp zIn, ?_, Or.inr kindZ⟩
      rw [← M.lineOfEdge_eq_of_edgePrecedes prec₂]
      exact atomOnLine_of_edgeAt M serialZ.1

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
