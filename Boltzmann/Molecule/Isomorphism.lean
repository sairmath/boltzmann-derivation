module

public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.Labeling

/-!
# Molecule structure isomorphisms

This file defines carrier-level isomorphism for the unlabeled molecule
structure of paper Definition 3.1.  The five finite identity carriers may be
renamed, but atom kinds, edge forms (including end status), every atomic
incidence map and side, particle-line ownership, all layer data, and the
unordered endpoints of every initial-link identity must commute exactly.

This notion is deliberately separate from Definition 3.3's
`RootEquivalent`.  That relation compares two label assignments on one fixed
molecule structure and forgets only non-root labels.  In particular, the
present file neither quotients `MoleculeData` by carrier isomorphism nor uses
carrier isomorphism as the paper's equivalence class `[M]` in Definition 3.20.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace FinishLayer

/-- A bounds-independent exact code for a finish layer.  `none` is the root
sentinel and `some k` is the physical layer with numerical index `k`.

Together with equality of layer bounds this code is injective, so using it in
the isomorphism structure does not weaken preservation of finish layers.
-/
def exactCode {bounds : LayerBounds} : FinishLayer bounds → Option ℕ
  | .physical layer => some layer.1
  | .rootSentinel => none

@[simp] theorem exactCode_physical {bounds : LayerBounds}
    (layer : AtomLayer bounds) :
    exactCode (.physical layer) = some layer.1 :=
  rfl

@[simp] theorem exactCode_rootSentinel {bounds : LayerBounds} :
    exactCode (.rootSentinel : FinishLayer bounds) = none :=
  rfl

theorem exactCode_injective {bounds : LayerBounds} :
    Function.Injective (@exactCode bounds) := by
  intro first second h
  cases first with
  | physical first =>
      cases second with
      | physical second =>
          simp only [exactCode_physical, Option.some.injEq] at h
          congr
          exact Subtype.ext h
      | rootSentinel => simp at h
  | rootSentinel =>
      cases second with
      | physical second => simp at h
      | rootSentinel => rfl

end FinishLayer

namespace AtomLayer

/-- Transport a physical layer across equality of the complete layer bounds. -/
def cast {first second : LayerBounds} (h : first = second) :
    AtomLayer first → AtomLayer second :=
  h ▸ id

@[simp] theorem cast_rfl {bounds : LayerBounds} (layer : AtomLayer bounds) :
    cast rfl layer = layer :=
  rfl

@[simp] theorem val_cast {first second : LayerBounds} (h : first = second)
    (layer : AtomLayer first) : (cast h layer).1 = layer.1 := by
  cases h
  rfl

end AtomLayer

namespace FinishLayer

/-- Transport a physical/root finish value across equality of layer bounds. -/
def cast {first second : LayerBounds} (h : first = second) :
    FinishLayer first → FinishLayer second :=
  h ▸ id

@[simp] theorem cast_rfl {bounds : LayerBounds}
    (finish : FinishLayer bounds) : cast rfl finish = finish :=
  rfl

@[simp] theorem exactCode_cast {first second : LayerBounds}
    (h : first = second) (finish : FinishLayer first) :
    exactCode (cast h finish) = exactCode finish := by
  cases h
  rfl

@[simp] theorem cast_eq_rootSentinel_iff {first second : LayerBounds}
    (h : first = second) (finish : FinishLayer first) :
    cast h finish = (.rootSentinel : FinishLayer second) ↔
      finish = .rootSentinel := by
  cases h
  rfl

@[simp] theorem contains_cast {first second : LayerBounds}
    (h : first = second) (finish : FinishLayer first)
    (layer : AtomLayer first) :
    (cast h finish).Contains (AtomLayer.cast h layer) ↔
      finish.Contains layer := by
  cases h
  rfl

@[simp] theorem strictlyAfter_cast {first second : LayerBounds}
    (h : first = second) (finish : FinishLayer first)
    (layer : AtomLayer first) :
    (cast h finish).StrictlyAfter (AtomLayer.cast h layer) ↔
      finish.StrictlyAfter layer := by
  cases h
  rfl

end FinishLayer

/-- Exact renaming of the five finite identity carriers of `RawIncidence`.

The commuting laws list every field of `RawIncidence`; consequently no
incidence multiplicity, parallel edge, local side, end status, or line owner
can be lost by an isomorphism.
-/
@[ext] structure RawIncidenceIso (source target : RawIncidence) where
  atomEquiv : source.Atom ≃ target.Atom
  edgeEquiv : source.Edge ≃ target.Edge
  portEquiv : source.Port ≃ target.Port
  lineEquiv : source.Line ≃ target.Line
  linkEquiv : source.Link ≃ target.Link
  atomKind_map : ∀ atom,
    target.atomKind (atomEquiv atom) = source.atomKind atom
  edgeForm_map : ∀ edge,
    target.edgeForm (edgeEquiv edge) = source.edgeForm edge
  portEdge_map : ∀ port,
    target.portEdge (portEquiv port) = edgeEquiv (source.portEdge port)
  portAtom_map : ∀ port,
    target.portAtom (portEquiv port) = atomEquiv (source.portAtom port)
  portSide_map : ∀ port,
    target.portSide (portEquiv port) = source.portSide port
  lineOfEdge_map : ∀ edge,
    target.lineOfEdge (edgeEquiv edge) = lineEquiv (source.lineOfEdge edge)

namespace RawIncidenceIso

/-- Identity renaming of raw incidence data. -/
def refl (M : RawIncidence) : RawIncidenceIso M M where
  atomEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  portEquiv := Equiv.refl _
  lineEquiv := Equiv.refl _
  linkEquiv := Equiv.refl _
  atomKind_map _ := rfl
  edgeForm_map _ := rfl
  portEdge_map _ := rfl
  portAtom_map _ := rfl
  portSide_map _ := rfl
  lineOfEdge_map _ := rfl

/-- Inverse renaming of raw incidence data. -/
def symm {source target : RawIncidence}
    (iso : RawIncidenceIso source target) : RawIncidenceIso target source where
  atomEquiv := iso.atomEquiv.symm
  edgeEquiv := iso.edgeEquiv.symm
  portEquiv := iso.portEquiv.symm
  lineEquiv := iso.lineEquiv.symm
  linkEquiv := iso.linkEquiv.symm
  atomKind_map atom := by
    simpa using (iso.atomKind_map (iso.atomEquiv.symm atom)).symm
  edgeForm_map edge := by
    simpa using (iso.edgeForm_map (iso.edgeEquiv.symm edge)).symm
  portEdge_map port := by
    apply iso.edgeEquiv.injective
    simpa using (iso.portEdge_map (iso.portEquiv.symm port)).symm
  portAtom_map port := by
    apply iso.atomEquiv.injective
    simpa using (iso.portAtom_map (iso.portEquiv.symm port)).symm
  portSide_map port := by
    simpa using (iso.portSide_map (iso.portEquiv.symm port)).symm
  lineOfEdge_map edge := by
    apply iso.lineEquiv.injective
    simpa using (iso.lineOfEdge_map (iso.edgeEquiv.symm edge)).symm

/-- Composition of exact raw-incidence renamings. -/
def trans {first second third : RawIncidence}
    (left : RawIncidenceIso first second)
    (right : RawIncidenceIso second third) : RawIncidenceIso first third where
  atomEquiv := left.atomEquiv.trans right.atomEquiv
  edgeEquiv := left.edgeEquiv.trans right.edgeEquiv
  portEquiv := left.portEquiv.trans right.portEquiv
  lineEquiv := left.lineEquiv.trans right.lineEquiv
  linkEquiv := left.linkEquiv.trans right.linkEquiv
  atomKind_map atom :=
    (right.atomKind_map (left.atomEquiv atom)).trans (left.atomKind_map atom)
  edgeForm_map edge :=
    (right.edgeForm_map (left.edgeEquiv edge)).trans (left.edgeForm_map edge)
  portEdge_map port := by
    change third.portEdge (right.portEquiv (left.portEquiv port)) =
      right.edgeEquiv (left.edgeEquiv (first.portEdge port))
    rw [right.portEdge_map, left.portEdge_map]
  portAtom_map port := by
    change third.portAtom (right.portEquiv (left.portEquiv port)) =
      right.atomEquiv (left.atomEquiv (first.portAtom port))
    rw [right.portAtom_map, left.portAtom_map]
  portSide_map port :=
    (right.portSide_map (left.portEquiv port)).trans (left.portSide_map port)
  lineOfEdge_map edge := by
    change third.lineOfEdge (right.edgeEquiv (left.edgeEquiv edge)) =
      right.lineEquiv (left.lineEquiv (first.lineOfEdge edge))
    rw [right.lineOfEdge_map, left.lineOfEdge_map]

@[simp] theorem refl_trans {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    (refl source).trans iso = iso := by
  apply RawIncidenceIso.ext <;> apply Equiv.ext <;> intro value <;> rfl

@[simp] theorem trans_refl {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    iso.trans (refl target) = iso := by
  apply RawIncidenceIso.ext <;> apply Equiv.ext <;> intro value <;> rfl

@[simp] theorem symm_symm {source target : RawIncidence}
    (iso : RawIncidenceIso source target) : iso.symm.symm = iso := by
  apply RawIncidenceIso.ext <;> apply Equiv.ext <;> intro value <;>
    simp [RawIncidenceIso.symm]

@[simp] theorem trans_symm {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    iso.trans iso.symm = refl source := by
  apply RawIncidenceIso.ext <;> apply Equiv.ext <;> intro value <;>
    simp [RawIncidenceIso.trans, RawIncidenceIso.symm, RawIncidenceIso.refl]

@[simp] theorem symm_trans {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    iso.symm.trans iso = refl target := by
  apply RawIncidenceIso.ext <;> apply Equiv.ext <;> intro value <;>
    simp [RawIncidenceIso.trans, RawIncidenceIso.symm, RawIncidenceIso.refl]

@[simp] theorem trans_assoc {first second third fourth : RawIncidence}
    (firstIso : RawIncidenceIso first second)
    (secondIso : RawIncidenceIso second third)
    (thirdIso : RawIncidenceIso third fourth) :
    (firstIso.trans secondIso).trans thirdIso =
      firstIso.trans (secondIso.trans thirdIso) := by
  apply RawIncidenceIso.ext <;> apply Equiv.ext <;> intro value <;> rfl

@[simp] theorem refl_atomEquiv_apply (M : RawIncidence) (atom : M.Atom) :
    (refl M).atomEquiv atom = atom := rfl

@[simp] theorem refl_edgeEquiv_apply (M : RawIncidence) (edge : M.Edge) :
    (refl M).edgeEquiv edge = edge := rfl

@[simp] theorem refl_portEquiv_apply (M : RawIncidence) (port : M.Port) :
    (refl M).portEquiv port = port := rfl

@[simp] theorem refl_lineEquiv_apply (M : RawIncidence) (line : M.Line) :
    (refl M).lineEquiv line = line := rfl

@[simp] theorem refl_linkEquiv_apply (M : RawIncidence) (link : M.Link) :
    (refl M).linkEquiv link = link := rfl

@[simp] theorem trans_atomEquiv_apply {first second third : RawIncidence}
    (left : RawIncidenceIso first second)
    (right : RawIncidenceIso second third) (atom : first.Atom) :
    (left.trans right).atomEquiv atom = right.atomEquiv (left.atomEquiv atom) :=
  rfl

@[simp] theorem trans_edgeEquiv_apply {first second third : RawIncidence}
    (left : RawIncidenceIso first second)
    (right : RawIncidenceIso second third) (edge : first.Edge) :
    (left.trans right).edgeEquiv edge = right.edgeEquiv (left.edgeEquiv edge) :=
  rfl

@[simp] theorem trans_portEquiv_apply {first second third : RawIncidence}
    (left : RawIncidenceIso first second)
    (right : RawIncidenceIso second third) (port : first.Port) :
    (left.trans right).portEquiv port = right.portEquiv (left.portEquiv port) :=
  rfl

@[simp] theorem trans_lineEquiv_apply {first second third : RawIncidence}
    (left : RawIncidenceIso first second)
    (right : RawIncidenceIso second third) (line : first.Line) :
    (left.trans right).lineEquiv line = right.lineEquiv (left.lineEquiv line) :=
  rfl

@[simp] theorem trans_linkEquiv_apply {first second third : RawIncidence}
    (left : RawIncidenceIso first second)
    (right : RawIncidenceIso second third) (link : first.Link) :
    (left.trans right).linkEquiv link = right.linkEquiv (left.linkEquiv link) :=
  rfl

/-! ## Transport of primitive and derived incidence predicates -/

theorem atomKind_eq_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (atom : source.Atom)
    (kind : AtomKind) :
    target.atomKind (iso.atomEquiv atom) = kind ↔
      source.atomKind atom = kind := by
  rw [iso.atomKind_map]

theorem edgeForm_eq_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (edge : source.Edge)
    (form : EdgeForm) :
    target.edgeForm (iso.edgeEquiv edge) = form ↔
      source.edgeForm edge = form := by
  rw [iso.edgeForm_map]

theorem portEdge_eq_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (port : source.Port)
    (edge : source.Edge) :
    target.portEdge (iso.portEquiv port) = iso.edgeEquiv edge ↔
      source.portEdge port = edge := by
  rw [iso.portEdge_map]
  exact iso.edgeEquiv.injective.eq_iff

theorem portAtom_eq_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (port : source.Port)
    (atom : source.Atom) :
    target.portAtom (iso.portEquiv port) = iso.atomEquiv atom ↔
      source.portAtom port = atom := by
  rw [iso.portAtom_map]
  exact iso.atomEquiv.injective.eq_iff

theorem portSide_eq_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (port : source.Port)
    (side : Side) :
    target.portSide (iso.portEquiv port) = side ↔
      source.portSide port = side := by
  rw [iso.portSide_map]

theorem lineOfEdge_eq_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (edge : source.Edge)
    (line : source.Line) :
    target.lineOfEdge (iso.edgeEquiv edge) = iso.lineEquiv line ↔
      source.lineOfEdge edge = line := by
  rw [iso.lineOfEdge_map]
  exact iso.lineEquiv.injective.eq_iff

theorem edgeAtAtomOnSide {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {atom : source.Atom}
    {side : Side} {edge : source.Edge}
    (h : source.EdgeAtAtomOnSide atom side edge) :
    target.EdgeAtAtomOnSide (iso.atomEquiv atom) side (iso.edgeEquiv edge) := by
  rw [target.edgeAtAtomOnSide_iff]
  rcases (source.edgeAtAtomOnSide_iff atom side edge).mp h with
    ⟨port, hAtom, hSide, hEdge⟩
  refine ⟨iso.portEquiv port, ?_, ?_, ?_⟩
  · rw [iso.portAtom_map, hAtom]
  · exact (iso.portSide_map port).trans hSide
  · rw [iso.portEdge_map, hEdge]

theorem edgeAtAtomOnSide_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (atom : source.Atom)
    (side : Side) (edge : source.Edge) :
    target.EdgeAtAtomOnSide (iso.atomEquiv atom) side (iso.edgeEquiv edge) ↔
      source.EdgeAtAtomOnSide atom side edge :=
  ⟨fun h => by simpa [RawIncidenceIso.symm] using iso.symm.edgeAtAtomOnSide h,
    iso.edgeAtAtomOnSide⟩

theorem serialAt {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {atom : source.Atom}
    {bottom top : source.Edge} (h : source.SerialAt atom bottom top) :
    target.SerialAt (iso.atomEquiv atom) (iso.edgeEquiv bottom)
      (iso.edgeEquiv top) := by
  refine ⟨iso.edgeAtAtomOnSide h.1, iso.edgeAtAtomOnSide h.2.1, ?_⟩
  rw [iso.lineOfEdge_map, iso.lineOfEdge_map, h.2.2]

theorem serialAt_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (atom : source.Atom)
    (bottom top : source.Edge) :
    target.SerialAt (iso.atomEquiv atom) (iso.edgeEquiv bottom)
        (iso.edgeEquiv top) ↔ source.SerialAt atom bottom top :=
  ⟨fun h => by simpa [RawIncidenceIso.symm] using iso.symm.serialAt h,
    iso.serialAt⟩

theorem parentVia {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {edge : source.Edge}
    {parent child : source.Atom} (h : source.ParentVia edge parent child) :
    target.ParentVia (iso.edgeEquiv edge) (iso.atomEquiv parent)
      (iso.atomEquiv child) := by
  exact ⟨(iso.edgeForm_map edge).trans h.1,
    iso.edgeAtAtomOnSide h.2.1, iso.edgeAtAtomOnSide h.2.2⟩

theorem parentVia_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (edge : source.Edge)
    (parent child : source.Atom) :
    target.ParentVia (iso.edgeEquiv edge) (iso.atomEquiv parent)
        (iso.atomEquiv child) ↔ source.ParentVia edge parent child :=
  ⟨fun h => by simpa [RawIncidenceIso.symm] using iso.symm.parentVia h,
    iso.parentVia⟩

theorem parent {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {parent child : source.Atom}
    (h : source.Parent parent child) :
    target.Parent (iso.atomEquiv parent) (iso.atomEquiv child) := by
  rcases h with ⟨edge, hedge⟩
  exact ⟨iso.edgeEquiv edge, iso.parentVia hedge⟩

theorem parent_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (parent child : source.Atom) :
    target.Parent (iso.atomEquiv parent) (iso.atomEquiv child) ↔
      source.Parent parent child :=
  ⟨fun h => by simpa [RawIncidenceIso.symm] using iso.symm.parent h,
    iso.parent⟩

theorem atomOnLine {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {atom : source.Atom}
    {line : source.Line} (h : source.AtomOnLine atom line) :
    target.AtomOnLine (iso.atomEquiv atom) (iso.lineEquiv line) := by
  rcases h with ⟨port, hAtom, hLine⟩
  refine ⟨iso.portEquiv port, ?_, ?_⟩
  · rw [iso.portAtom_map, hAtom]
  · rw [iso.portEdge_map, iso.lineOfEdge_map, hLine]

theorem atomOnLine_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (atom : source.Atom)
    (line : source.Line) :
    target.AtomOnLine (iso.atomEquiv atom) (iso.lineEquiv line) ↔
      source.AtomOnLine atom line :=
  ⟨fun h => by simpa [RawIncidenceIso.symm] using iso.symm.atomOnLine h,
    iso.atomOnLine⟩

theorem isEndOnSide {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {side : Side}
    {edge : source.Edge} (h : source.IsEndOnSide side edge) :
    target.IsEndOnSide side (iso.edgeEquiv edge) := by
  rw [source.isEndOnSide_iff] at h
  rw [target.isEndOnSide_iff]
  have hEnd : iso.edgeEquiv edge ∈ target.endEdges := by
    rw [target.mem_endEdges]
    rw [source.mem_endEdges] at h
    simpa only [iso.edgeForm_map] using h.1
  refine ⟨hEnd, ?_⟩
  rcases h.2 with hEmpty | ⟨port, hPort, hSide⟩
  · exact Or.inl (by simpa only [iso.edgeForm_map] using hEmpty)
  · refine Or.inr ⟨iso.portEquiv port, ?_, ?_⟩
    · rw [target.mem_portsOfEdge, iso.portEdge_map]
      exact congrArg iso.edgeEquiv (source.mem_portsOfEdge edge port |>.mp hPort)
    · exact (iso.portSide_map port).trans hSide

theorem isEndOnSide_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (side : Side)
    (edge : source.Edge) :
    target.IsEndOnSide side (iso.edgeEquiv edge) ↔
      source.IsEndOnSide side edge :=
  ⟨fun h => by simpa [RawIncidenceIso.symm] using iso.symm.isEndOnSide h,
    iso.isEndOnSide⟩

theorem isBottomEnd_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (edge : source.Edge) :
    target.IsBottomEnd (iso.edgeEquiv edge) ↔ source.IsBottomEnd edge :=
  iso.isEndOnSide_iff .bottom edge

theorem isTopEnd_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (edge : source.Edge) :
    target.IsTopEnd (iso.edgeEquiv edge) ↔ source.IsTopEnd edge :=
  iso.isEndOnSide_iff .top edge

/-- The derived bijection on bottom ends. -/
def bottomEndEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) : source.BottomEnd ≃ target.BottomEnd where
  toFun endEdge := ⟨iso.edgeEquiv endEdge.1,
    (iso.isBottomEnd_iff endEdge.1).2 endEdge.2⟩
  invFun endEdge := ⟨iso.edgeEquiv.symm endEdge.1,
    (iso.symm.isBottomEnd_iff endEdge.1).2 endEdge.2⟩
  left_inv endEdge := by ext; simp
  right_inv endEdge := by ext; simp

/-- The derived bijection on top ends. -/
def topEndEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) : source.TopEnd ≃ target.TopEnd where
  toFun endEdge := ⟨iso.edgeEquiv endEdge.1,
    (iso.isTopEnd_iff endEdge.1).2 endEdge.2⟩
  invFun endEdge := ⟨iso.edgeEquiv.symm endEdge.1,
    (iso.symm.isTopEnd_iff endEdge.1).2 endEdge.2⟩
  left_inv endEdge := by ext; simp
  right_inv endEdge := by ext; simp

@[simp] theorem coe_bottomEndEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (endEdge : source.BottomEnd) :
    (iso.bottomEndEquiv endEdge).1 = iso.edgeEquiv endEdge.1 :=
  rfl

@[simp] theorem coe_topEndEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (endEdge : source.TopEnd) :
    (iso.topEndEquiv endEdge).1 = iso.edgeEquiv endEdge.1 :=
  rfl

@[simp] theorem bottomEndEquiv_refl_apply (M : RawIncidence)
    (endEdge : M.BottomEnd) :
    (refl M).bottomEndEquiv endEdge = endEdge := by
  ext
  rfl

@[simp] theorem topEndEquiv_refl_apply (M : RawIncidence)
    (endEdge : M.TopEnd) :
    (refl M).topEndEquiv endEdge = endEdge := by
  ext
  rfl

@[simp] theorem bottomEndEquiv_trans_apply
    {first second third : RawIncidence}
    (left : RawIncidenceIso first second)
    (right : RawIncidenceIso second third) (endEdge : first.BottomEnd) :
    (left.trans right).bottomEndEquiv endEdge =
      right.bottomEndEquiv (left.bottomEndEquiv endEdge) := by
  ext
  rfl

@[simp] theorem topEndEquiv_trans_apply
    {first second third : RawIncidence}
    (left : RawIncidenceIso first second)
    (right : RawIncidenceIso second third) (endEdge : first.TopEnd) :
    (left.trans right).topEndEquiv endEdge =
      right.topEndEquiv (left.topEndEquiv endEdge) := by
  ext
  rfl

/-! ### Exact finite-fiber transport -/

/-- Port incidences belonging to one edge are carried bijectively. -/
def portsOfEdgeEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (edge : source.Edge) :
    {port // port ∈ source.portsOfEdge edge} ≃
      {port // port ∈ target.portsOfEdge (iso.edgeEquiv edge)} where
  toFun port := ⟨iso.portEquiv port.1, by
    rw [target.mem_portsOfEdge, iso.portEdge_map]
    exact congrArg iso.edgeEquiv
      ((source.mem_portsOfEdge edge port.1).mp port.2)⟩
  invFun port := ⟨iso.portEquiv.symm port.1, by
    have h := iso.symm.portEdge_map port.1
    have hport := (target.mem_portsOfEdge (iso.edgeEquiv edge) port.1).mp port.2
    rw [source.mem_portsOfEdge]
    simpa [RawIncidenceIso.symm, hport] using h⟩
  left_inv port := by ext; simp
  right_inv port := by ext; simp

/-- Side-specific port incidences belonging to one edge are carried
bijectively. -/
def portsOfEdgeOnSideEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (edge : source.Edge) (side : Side) :
    {port // port ∈ source.portsOfEdgeOnSide edge side} ≃
      {port // port ∈
        target.portsOfEdgeOnSide (iso.edgeEquiv edge) side} where
  toFun port := ⟨iso.portEquiv port.1, by
    rw [target.mem_portsOfEdgeOnSide]
    have hport :=
      (source.mem_portsOfEdgeOnSide edge side port.1).mp port.2
    exact ⟨by rw [iso.portEdge_map, hport.1],
      (iso.portSide_map port.1).trans hport.2⟩⟩
  invFun port := ⟨iso.portEquiv.symm port.1, by
    rw [source.mem_portsOfEdgeOnSide]
    have hport :=
      (target.mem_portsOfEdgeOnSide (iso.edgeEquiv edge) side port.1).mp
        port.2
    constructor
    · have h := iso.symm.portEdge_map port.1
      simpa [RawIncidenceIso.symm, hport.1] using h
    · have h := iso.symm.portSide_map port.1
      simpa [RawIncidenceIso.symm, hport.2] using h⟩
  left_inv port := by ext; simp
  right_inv port := by ext; simp

/-- Side-specific incidences at one atom are carried bijectively. -/
def portsAtAtomOnSideEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (atom : source.Atom) (side : Side) :
    {port // port ∈ source.portsAtAtomOnSide atom side} ≃
      {port // port ∈
        target.portsAtAtomOnSide (iso.atomEquiv atom) side} where
  toFun port := ⟨iso.portEquiv port.1, by
    rw [target.mem_portsAtAtomOnSide]
    have hport :=
      (source.mem_portsAtAtomOnSide atom side port.1).mp port.2
    exact ⟨by rw [iso.portAtom_map, hport.1],
      (iso.portSide_map port.1).trans hport.2⟩⟩
  invFun port := ⟨iso.portEquiv.symm port.1, by
    rw [source.mem_portsAtAtomOnSide]
    have hport :=
      (target.mem_portsAtAtomOnSide (iso.atomEquiv atom) side port.1).mp
        port.2
    constructor
    · have h := iso.symm.portAtom_map port.1
      simpa [RawIncidenceIso.symm, hport.1] using h
    · have h := iso.symm.portSide_map port.1
      simpa [RawIncidenceIso.symm, hport.2] using h⟩
  left_inv port := by ext; simp
  right_inv port := by ext; simp

/-- Bottom ends owned by one particle line are carried bijectively. -/
def bottomEndsOfLineEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (line : source.Line) :
    {edge // edge ∈ source.bottomEndsOfLine line} ≃
      {edge // edge ∈
        target.bottomEndsOfLine (iso.lineEquiv line)} where
  toFun edge := ⟨iso.edgeEquiv edge.1, by
    rw [target.mem_bottomEndsOfLine]
    have hedge := (source.mem_bottomEndsOfLine line edge.1).mp edge.2
    exact ⟨(iso.isBottomEnd_iff edge.1).2 hedge.1,
      by rw [iso.lineOfEdge_map, hedge.2]⟩⟩
  invFun edge := ⟨iso.edgeEquiv.symm edge.1, by
    rw [source.mem_bottomEndsOfLine]
    have hedge :=
      (target.mem_bottomEndsOfLine (iso.lineEquiv line) edge.1).mp edge.2
    constructor
    · exact (iso.symm.isBottomEnd_iff edge.1).2 hedge.1
    · have h := iso.symm.lineOfEdge_map edge.1
      simpa [RawIncidenceIso.symm, hedge.2] using h⟩
  left_inv edge := by ext; simp
  right_inv edge := by ext; simp

/-- Top ends owned by one particle line are carried bijectively. -/
def topEndsOfLineEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (line : source.Line) :
    {edge // edge ∈ source.topEndsOfLine line} ≃
      {edge // edge ∈ target.topEndsOfLine (iso.lineEquiv line)} where
  toFun edge := ⟨iso.edgeEquiv edge.1, by
    rw [target.mem_topEndsOfLine]
    have hedge := (source.mem_topEndsOfLine line edge.1).mp edge.2
    exact ⟨(iso.isTopEnd_iff edge.1).2 hedge.1,
      by rw [iso.lineOfEdge_map, hedge.2]⟩⟩
  invFun edge := ⟨iso.edgeEquiv.symm edge.1, by
    rw [source.mem_topEndsOfLine]
    have hedge :=
      (target.mem_topEndsOfLine (iso.lineEquiv line) edge.1).mp edge.2
    constructor
    · exact (iso.symm.isTopEnd_iff edge.1).2 hedge.1
    · have h := iso.symm.lineOfEdge_map edge.1
      simpa [RawIncidenceIso.symm, hedge.2] using h⟩
  left_inv edge := by ext; simp
  right_inv edge := by ext; simp

theorem card_portsOfEdge {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (edge : source.Edge) :
    (target.portsOfEdge (iso.edgeEquiv edge)).card =
      (source.portsOfEdge edge).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (iso.portsOfEdgeEquiv edge)).symm

theorem card_portsOfEdgeOnSide {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (edge : source.Edge) (side : Side) :
    (target.portsOfEdgeOnSide (iso.edgeEquiv edge) side).card =
      (source.portsOfEdgeOnSide edge side).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (iso.portsOfEdgeOnSideEquiv edge side)).symm

theorem card_portsAtAtomOnSide {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (atom : source.Atom) (side : Side) :
    (target.portsAtAtomOnSide (iso.atomEquiv atom) side).card =
      (source.portsAtAtomOnSide atom side).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (iso.portsAtAtomOnSideEquiv atom side)).symm

theorem card_bottomEndsOfLine {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (line : source.Line) :
    (target.bottomEndsOfLine (iso.lineEquiv line)).card =
      (source.bottomEndsOfLine line).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (iso.bottomEndsOfLineEquiv line)).symm

theorem card_topEndsOfLine {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (line : source.Line) :
    (target.topEndsOfLine (iso.lineEquiv line)).card =
      (source.topEndsOfLine line).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (iso.topEndsOfLineEquiv line)).symm

/-! ### Transport of incidence well-formedness -/

theorem bondsHaveTwoPorts {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (h : source.BondsHaveTwoPorts) : target.BondsHaveTwoPorts := by
  intro targetEdge hBond
  let sourceEdge := iso.edgeEquiv.symm targetEdge
  have htarget : iso.edgeEquiv sourceEdge = targetEdge :=
    iso.edgeEquiv.apply_symm_apply targetEdge
  have hSourceBond : source.edgeForm sourceEdge = .bond :=
    (iso.edgeForm_map sourceEdge).symm.trans (by simpa [htarget] using hBond)
  calc
    (target.portsOfEdge targetEdge).card =
        (target.portsOfEdge (iso.edgeEquiv sourceEdge)).card := by rw [htarget]
    _ = (source.portsOfEdge sourceEdge).card := iso.card_portsOfEdge sourceEdge
    _ = 2 := h sourceEdge hSourceBond

theorem bondsHaveTwoPorts_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    target.BondsHaveTwoPorts ↔ source.BondsHaveTwoPorts :=
  ⟨iso.symm.bondsHaveTwoPorts, iso.bondsHaveTwoPorts⟩

theorem nonemptyEndsHaveOnePort {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (h : source.NonemptyEndsHaveOnePort) :
    target.NonemptyEndsHaveOnePort := by
  intro targetEdge status hEnd
  let sourceEdge := iso.edgeEquiv.symm targetEdge
  have htarget : iso.edgeEquiv sourceEdge = targetEdge :=
    iso.edgeEquiv.apply_symm_apply targetEdge
  have hSourceEnd : source.edgeForm sourceEdge = .nonemptyEnd status :=
    (iso.edgeForm_map sourceEdge).symm.trans (by simpa [htarget] using hEnd)
  calc
    (target.portsOfEdge targetEdge).card =
        (target.portsOfEdge (iso.edgeEquiv sourceEdge)).card := by rw [htarget]
    _ = (source.portsOfEdge sourceEdge).card := iso.card_portsOfEdge sourceEdge
    _ = 1 := h sourceEdge status hSourceEnd

theorem emptyEndsHaveNoPorts {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (h : source.EmptyEndsHaveNoPorts) : target.EmptyEndsHaveNoPorts := by
  intro targetEdge hEnd
  let sourceEdge := iso.edgeEquiv.symm targetEdge
  have htarget : iso.edgeEquiv sourceEdge = targetEdge :=
    iso.edgeEquiv.apply_symm_apply targetEdge
  have hSourceEnd : source.edgeForm sourceEdge = .emptyEnd :=
    (iso.edgeForm_map sourceEdge).symm.trans (by simpa [htarget] using hEnd)
  calc
    (target.portsOfEdge targetEdge).card =
        (target.portsOfEdge (iso.edgeEquiv sourceEdge)).card := by rw [htarget]
    _ = (source.portsOfEdge sourceEdge).card := iso.card_portsOfEdge sourceEdge
    _ = 0 := h sourceEdge hSourceEnd

theorem atomsHaveTwoTopPorts {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (h : source.AtomsHaveTwoTopPorts) : target.AtomsHaveTwoTopPorts := by
  intro targetAtom
  let sourceAtom := iso.atomEquiv.symm targetAtom
  have htarget : iso.atomEquiv sourceAtom = targetAtom :=
    iso.atomEquiv.apply_symm_apply targetAtom
  calc
    (target.topPortsAt targetAtom).card =
        (target.portsAtAtomOnSide (iso.atomEquiv sourceAtom) .top).card := by
          rw [htarget]
          rfl
    _ = (source.portsAtAtomOnSide sourceAtom .top).card :=
      iso.card_portsAtAtomOnSide sourceAtom .top
    _ = 2 := h sourceAtom

theorem atomsHaveTwoBottomPorts {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (h : source.AtomsHaveTwoBottomPorts) : target.AtomsHaveTwoBottomPorts := by
  intro targetAtom
  let sourceAtom := iso.atomEquiv.symm targetAtom
  have htarget : iso.atomEquiv sourceAtom = targetAtom :=
    iso.atomEquiv.apply_symm_apply targetAtom
  calc
    (target.bottomPortsAt targetAtom).card =
        (target.portsAtAtomOnSide (iso.atomEquiv sourceAtom) .bottom).card := by
          rw [htarget]
          rfl
    _ = (source.portsAtAtomOnSide sourceAtom .bottom).card :=
      iso.card_portsAtAtomOnSide sourceAtom .bottom
    _ = 2 := h sourceAtom

theorem bondOrientationWellFormed {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (h : source.BondOrientationWellFormed) :
    target.BondOrientationWellFormed where
  bottomPort_card targetEdge hBond := by
    let sourceEdge := iso.edgeEquiv.symm targetEdge
    have htarget : iso.edgeEquiv sourceEdge = targetEdge :=
      iso.edgeEquiv.apply_symm_apply targetEdge
    have hSourceBond : source.edgeForm sourceEdge = .bond :=
      (iso.edgeForm_map sourceEdge).symm.trans (by simpa [htarget] using hBond)
    calc
      (target.portsOfEdgeOnSide targetEdge .bottom).card =
          (target.portsOfEdgeOnSide (iso.edgeEquiv sourceEdge) .bottom).card := by
            rw [htarget]
      _ = (source.portsOfEdgeOnSide sourceEdge .bottom).card :=
        iso.card_portsOfEdgeOnSide sourceEdge .bottom
      _ = 1 := h.bottomPort_card sourceEdge hSourceBond
  topPort_card targetEdge hBond := by
    let sourceEdge := iso.edgeEquiv.symm targetEdge
    have htarget : iso.edgeEquiv sourceEdge = targetEdge :=
      iso.edgeEquiv.apply_symm_apply targetEdge
    have hSourceBond : source.edgeForm sourceEdge = .bond :=
      (iso.edgeForm_map sourceEdge).symm.trans (by simpa [htarget] using hBond)
    calc
      (target.portsOfEdgeOnSide targetEdge .top).card =
          (target.portsOfEdgeOnSide (iso.edgeEquiv sourceEdge) .top).card := by
            rw [htarget]
      _ = (source.portsOfEdgeOnSide sourceEdge .top).card :=
        iso.card_portsOfEdgeOnSide sourceEdge .top
      _ = 1 := h.topPort_card sourceEdge hSourceBond

theorem lineEndWellFormed {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (h : source.LineEndWellFormed) :
    target.LineEndWellFormed where
  bottomEnd_card targetLine := by
    let sourceLine := iso.lineEquiv.symm targetLine
    have htarget : iso.lineEquiv sourceLine = targetLine :=
      iso.lineEquiv.apply_symm_apply targetLine
    calc
      (target.bottomEndsOfLine targetLine).card =
          (target.bottomEndsOfLine (iso.lineEquiv sourceLine)).card := by
            rw [htarget]
      _ = (source.bottomEndsOfLine sourceLine).card :=
        iso.card_bottomEndsOfLine sourceLine
      _ = 1 := h.bottomEnd_card sourceLine
  topEnd_card targetLine := by
    let sourceLine := iso.lineEquiv.symm targetLine
    have htarget : iso.lineEquiv sourceLine = targetLine :=
      iso.lineEquiv.apply_symm_apply targetLine
    calc
      (target.topEndsOfLine targetLine).card =
          (target.topEndsOfLine (iso.lineEquiv sourceLine)).card := by
            rw [htarget]
      _ = (source.topEndsOfLine sourceLine).card :=
        iso.card_topEndsOfLine sourceLine
      _ = 1 := h.topEnd_card sourceLine

theorem parentAcyclic {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (h : source.ParentAcyclic) :
    target.ParentAcyclic := by
  intro atom hcycle
  have hsource : Relation.TransGen source.Parent
      (iso.atomEquiv.symm atom) (iso.atomEquiv.symm atom) :=
    hcycle.lift iso.atomEquiv.symm fun _ _ hparent =>
      iso.symm.parent hparent
  exact h (iso.atomEquiv.symm atom) hsource

theorem parentAcyclic_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    target.ParentAcyclic ↔ source.ParentAcyclic :=
  ⟨iso.symm.parentAcyclic, iso.parentAcyclic⟩

/-! ### Exact particle-line path transport -/

/-- Rename every identity in an oriented particle-line traversal. -/
def mapLineTraversal {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {incoming top : source.Edge}
    {atom : source.Atom} :
    source.LineTraversal incoming atom top →
      target.LineTraversal (iso.edgeEquiv incoming) (iso.atomEquiv atom)
        (iso.edgeEquiv top)
  | .finish serial => .finish (iso.serialAt serial)
  | .step serial parentVia rest =>
      .step (iso.serialAt serial) (iso.parentVia parentVia)
        (iso.mapLineTraversal rest)

@[simp] theorem mapLineTraversal_edges {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {incoming top : source.Edge}
    {atom : source.Atom} (walk : source.LineTraversal incoming atom top) :
    (iso.mapLineTraversal walk).edges = walk.edges.map iso.edgeEquiv := by
  induction walk with
  | finish serial => rfl
  | step serial parentVia rest ih => simp [mapLineTraversal, ih]

@[simp] theorem mapLineTraversal_atoms {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {incoming top : source.Edge}
    {atom : source.Atom} (walk : source.LineTraversal incoming atom top) :
    (iso.mapLineTraversal walk).atoms = walk.atoms.map iso.atomEquiv := by
  induction walk with
  | finish serial => rfl
  | step serial parentVia rest ih => simp [mapLineTraversal, ih]

theorem mem_mapLineTraversal_edges_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {incoming top : source.Edge}
    {atom : source.Atom} (walk : source.LineTraversal incoming atom top)
    (edge : target.Edge) :
    edge ∈ (iso.mapLineTraversal walk).edges ↔
      iso.edgeEquiv.symm edge ∈ walk.edges := by
  rw [iso.mapLineTraversal_edges]
  constructor
  · intro hedge
    obtain ⟨sourceEdge, hmem, hmap⟩ := List.mem_map.mp hedge
    have : sourceEdge = iso.edgeEquiv.symm edge := by
      apply iso.edgeEquiv.injective
      simpa using hmap
    simpa [this] using hmem
  · intro hmem
    exact List.mem_map.mpr
      ⟨iso.edgeEquiv.symm edge, hmem, iso.edgeEquiv.apply_symm_apply edge⟩

theorem mem_edgesOfLine_map_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (line : source.Line)
    (edge : target.Edge) :
    edge ∈ target.edgesOfLine (iso.lineEquiv line) ↔
      iso.edgeEquiv.symm edge ∈ source.edgesOfLine line := by
  rw [target.mem_edgesOfLine, source.mem_edgesOfLine]
  have hmap := iso.lineOfEdge_map (iso.edgeEquiv.symm edge)
  simp only [Equiv.apply_symm_apply] at hmap
  constructor
  · intro htarget
    apply iso.lineEquiv.injective
    exact hmap.symm.trans htarget
  · intro hsource
    exact hmap.trans (congrArg iso.lineEquiv hsource)

theorem bottomEndOf_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (h : source.LineEndWellFormed)
    (line : source.Line) :
    (iso.lineEndWellFormed h).bottomEndOf (iso.lineEquiv line) =
      iso.bottomEndEquiv (h.bottomEndOf line) := by
  have hchosen := (iso.lineEndWellFormed h).bottomEndOf_lineOfEdge
    (iso.bottomEndEquiv (h.bottomEndOf line))
  rw [RawIncidenceIso.coe_bottomEndEquiv, iso.lineOfEdge_map,
    h.lineOfEdge_bottomEndOf] at hchosen
  exact hchosen

theorem topEndOf_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (h : source.LineEndWellFormed)
    (line : source.Line) :
    (iso.lineEndWellFormed h).topEndOf (iso.lineEquiv line) =
      iso.topEndEquiv (h.topEndOf line) := by
  have hchosen := (iso.lineEndWellFormed h).topEndOf_lineOfEdge
    (iso.topEndEquiv (h.topEndOf line))
  rw [RawIncidenceIso.coe_topEndEquiv, iso.lineOfEdge_map,
    h.lineOfEdge_topEndOf] at hchosen
  exact hchosen

theorem edgesOfLine_eq_singleton_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {line : source.Line}
    {edge : source.Edge} (h : source.edgesOfLine line = {edge}) :
    target.edgesOfLine (iso.lineEquiv line) = {iso.edgeEquiv edge} := by
  ext targetEdge
  rw [iso.mem_edgesOfLine_map_iff]
  have hmember : iso.edgeEquiv.symm targetEdge ∈
      source.edgesOfLine line ↔ iso.edgeEquiv.symm targetEdge = edge := by
    rw [h]
    simp
  rw [hmember]
  simp only [Finset.mem_singleton]
  constructor
  · intro hEq
    rw [← iso.edgeEquiv.apply_symm_apply targetEdge, hEq]
  · intro hEq
    apply iso.edgeEquiv.injective
    simpa using hEq

/-- Exact transport of Definition 3.1(2)'s empty/nonempty oriented path
alternative for one particle line. -/
theorem formsOrientedLinePath {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (ends : source.LineEndWellFormed)
    (line : source.Line) (h : source.FormsOrientedLinePath ends line) :
    target.FormsOrientedLinePath (iso.lineEndWellFormed ends)
      (iso.lineEquiv line) := by
  change
    (target.edgeForm
          ((iso.lineEndWellFormed ends).bottomEndOf
            (iso.lineEquiv line)).1 = .emptyEnd ∧
        target.edgesOfLine (iso.lineEquiv line) =
          {((iso.lineEndWellFormed ends).bottomEndOf
            (iso.lineEquiv line)).1}) ∨
      (target.edgeForm
          ((iso.lineEndWellFormed ends).bottomEndOf
            (iso.lineEquiv line)).1 ≠ .emptyEnd ∧
        target.edgeForm
          ((iso.lineEndWellFormed ends).topEndOf
            (iso.lineEquiv line)).1 ≠ .emptyEnd ∧
        ∃ (startAtom : target.Atom)
            (walk : target.LineTraversal
              ((iso.lineEndWellFormed ends).bottomEndOf
                (iso.lineEquiv line)).1 startAtom
              ((iso.lineEndWellFormed ends).topEndOf
                (iso.lineEquiv line)).1),
          walk.edges.Nodup ∧ walk.atoms.Nodup ∧
            walk.edges.toFinset = target.edgesOfLine (iso.lineEquiv line))
  rw [iso.bottomEndOf_map ends line, iso.topEndOf_map ends line]
  simp only [RawIncidenceIso.coe_bottomEndEquiv,
    RawIncidenceIso.coe_topEndEquiv]
  rcases h with hEmpty | hNonempty
  · refine Or.inl ⟨?_, ?_⟩
    · exact (iso.edgeForm_map (ends.bottomEndOf line).1).trans hEmpty.1
    · exact iso.edgesOfLine_eq_singleton_map hEmpty.2
  · rcases hNonempty with
      ⟨hBottom, hTop, startAtom, walk, hEdges, hAtoms, hExact⟩
    refine Or.inr ⟨?_, ?_, iso.atomEquiv startAtom,
      iso.mapLineTraversal walk, ?_, ?_, ?_⟩
    · intro hEmpty
      exact hBottom ((iso.edgeForm_map (ends.bottomEndOf line).1).symm.trans
        hEmpty)
    · intro hEmpty
      exact hTop ((iso.edgeForm_map (ends.topEndOf line).1).symm.trans hEmpty)
    · rw [iso.mapLineTraversal_edges]
      exact hEdges.map iso.edgeEquiv.injective
    · rw [iso.mapLineTraversal_atoms]
      exact hAtoms.map iso.atomEquiv.injective
    · ext targetEdge
      simp only [List.mem_toFinset]
      rw [iso.mem_mapLineTraversal_edges_iff,
        iso.mem_edgesOfLine_map_iff]
      simpa only [List.mem_toFinset] using
        (Finset.ext_iff.mp hExact (iso.edgeEquiv.symm targetEdge))

/-- The full particle-line path certificate is invariant under exact carrier
renaming. -/
theorem linePathWellFormed {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (h : source.LinePathWellFormed) :
    target.LinePathWellFormed where
  bondOrientation := iso.bondOrientationWellFormed h.bondOrientation
  nonemptyEndArity := iso.nonemptyEndsHaveOnePort h.nonemptyEndArity
  emptyEndArity := iso.emptyEndsHaveNoPorts h.emptyEndArity
  lineEnds := iso.lineEndWellFormed h.lineEnds
  formsPath targetLine := by
    let sourceLine := iso.lineEquiv.symm targetLine
    have hpath := iso.formsOrientedLinePath h.lineEnds sourceLine
      (h.formsPath sourceLine)
    simpa [sourceLine] using hpath

theorem linePathWellFormed_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    target.LinePathWellFormed ↔ source.LinePathWellFormed :=
  ⟨iso.symm.linePathWellFormed, iso.linePathWellFormed⟩

/-! ### Basic classification and cardinal invariants -/

theorem isFull {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (h : source.IsFull) :
    target.IsFull := by
  rw [target.isFull_iff_no_fixedEnd]
  have hSource := (source.isFull_iff_no_fixedEnd).mp h
  intro targetEdge hFixed
  let sourceEdge := iso.edgeEquiv.symm targetEdge
  have hmap := iso.edgeForm_map sourceEdge
  rw [iso.edgeEquiv.apply_symm_apply] at hmap
  exact hSource sourceEdge (hmap.symm.trans hFixed)

theorem isFull_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) : target.IsFull ↔ source.IsFull :=
  ⟨iso.symm.isFull, iso.isFull⟩

theorem isCMolecule {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (h : source.IsCMolecule) :
    target.IsCMolecule := by
  intro targetAtom
  let sourceAtom := iso.atomEquiv.symm targetAtom
  have hmap := iso.atomKind_map sourceAtom
  rw [iso.atomEquiv.apply_symm_apply] at hmap
  exact hmap.trans (h sourceAtom)

theorem isCMolecule_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    target.IsCMolecule ↔ source.IsCMolecule :=
  ⟨iso.symm.isCMolecule, iso.isCMolecule⟩

theorem atomNumber_eq {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    target.atomNumber = source.atomNumber := by
  simpa [RawIncidence.atomNumber, RawIncidence.atomFinset] using
    (Fintype.card_congr iso.atomEquiv).symm

theorem particleLineNumber_eq {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    target.particleLineNumber = source.particleLineNumber := by
  simpa [RawIncidence.particleLineNumber, RawIncidence.lineFinset] using
    (Fintype.card_congr iso.lineEquiv).symm

end RawIncidenceIso

/-! ## Exact isomorphism of bundled molecule data -/

/-- Carrier-level isomorphism of the complete stored `MoleculeData`.

Physical atom layers are subtypes of the stored bounds.  Equality of bounds
and equality of their numerical indices is exact because subtype proofs are
proof-irrelevant.  Finish layers use `FinishLayer.exactCode`, which preserves
both the physical/root constructor and the physical index.
-/
@[ext] structure MoleculeDataIso (source target : MoleculeData) where
  incidenceIso : RawIncidenceIso source.incidence target.incidence
  bounds_eq : source.layers.bounds = target.layers.bounds
  atomLayer_map : ∀ atom,
    (target.layers.atomLayer (incidenceIso.atomEquiv atom)).1 =
      (source.layers.atomLayer atom).1
  startLayer_map : ∀ line,
    (target.layers.startLayer (incidenceIso.lineEquiv line)).1 =
      (source.layers.startLayer line).1
  finishLayer_map : ∀ line,
    FinishLayer.exactCode
        (target.layers.finishLayer (incidenceIso.lineEquiv line)) =
      FinishLayer.exactCode (source.layers.finishLayer line)
  linkEnds_map : ∀ link,
    target.links.linkEnds (incidenceIso.linkEquiv link) =
      Sym2.map incidenceIso.bottomEndEquiv (source.links.linkEnds link)

namespace MoleculeDataIso

/-- Identity isomorphism of bundled molecule data. -/
def refl (data : MoleculeData) : MoleculeDataIso data data where
  incidenceIso := RawIncidenceIso.refl data.incidence
  bounds_eq := rfl
  atomLayer_map _ := rfl
  startLayer_map _ := rfl
  finishLayer_map _ := rfl
  linkEnds_map link := by
    change data.links.linkEnds link =
      Sym2.map (RawIncidenceIso.refl data.incidence).bottomEndEquiv
        (data.links.linkEnds link)
    have hfun :
        ((RawIncidenceIso.refl data.incidence).bottomEndEquiv :
          data.incidence.BottomEnd → data.incidence.BottomEnd) = id := by
      funext endEdge
      exact RawIncidenceIso.bottomEndEquiv_refl_apply data.incidence endEdge
    rw [hfun, Sym2.map_id]
    rfl

/-- Inverse isomorphism of bundled molecule data. -/
def symm {source target : MoleculeData}
    (iso : MoleculeDataIso source target) : MoleculeDataIso target source where
  incidenceIso := iso.incidenceIso.symm
  bounds_eq := iso.bounds_eq.symm
  atomLayer_map atom := by
    simpa [RawIncidenceIso.symm] using
      (iso.atomLayer_map (iso.incidenceIso.atomEquiv.symm atom)).symm
  startLayer_map line := by
    simpa [RawIncidenceIso.symm] using
      (iso.startLayer_map (iso.incidenceIso.lineEquiv.symm line)).symm
  finishLayer_map line := by
    simpa [RawIncidenceIso.symm] using
      (iso.finishLayer_map (iso.incidenceIso.lineEquiv.symm line)).symm
  linkEnds_map link := by
    change source.links.linkEnds (iso.incidenceIso.linkEquiv.symm link) =
      Sym2.map iso.incidenceIso.symm.bottomEndEquiv
        (target.links.linkEnds link)
    have hmap := iso.linkEnds_map (iso.incidenceIso.linkEquiv.symm link)
    simp only [Equiv.apply_symm_apply] at hmap
    rw [hmap]
    induction source.links.linkEnds
        (iso.incidenceIso.linkEquiv.symm link) using Sym2.inductionOn with
    | _ first second =>
        simp [RawIncidenceIso.bottomEndEquiv, RawIncidenceIso.symm]

/-- Composition of exact bundled-molecule isomorphisms. -/
def trans {first second third : MoleculeData}
    (left : MoleculeDataIso first second)
    (right : MoleculeDataIso second third) : MoleculeDataIso first third where
  incidenceIso := left.incidenceIso.trans right.incidenceIso
  bounds_eq := left.bounds_eq.trans right.bounds_eq
  atomLayer_map atom :=
    (right.atomLayer_map (left.incidenceIso.atomEquiv atom)).trans
      (left.atomLayer_map atom)
  startLayer_map line :=
    (right.startLayer_map (left.incidenceIso.lineEquiv line)).trans
      (left.startLayer_map line)
  finishLayer_map line :=
    (right.finishLayer_map (left.incidenceIso.lineEquiv line)).trans
      (left.finishLayer_map line)
  linkEnds_map link := by
    change third.links.linkEnds
        (right.incidenceIso.linkEquiv (left.incidenceIso.linkEquiv link)) =
      Sym2.map (left.incidenceIso.trans right.incidenceIso).bottomEndEquiv
        (first.links.linkEnds link)
    rw [right.linkEnds_map, left.linkEnds_map]
    induction first.links.linkEnds link using Sym2.inductionOn with
    | _ firstEnd secondEnd =>
        simp [RawIncidenceIso.bottomEndEquiv_trans_apply]

@[simp] theorem refl_trans {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    (refl source).trans iso = iso := by
  apply MoleculeDataIso.ext
  exact RawIncidenceIso.refl_trans iso.incidenceIso

@[simp] theorem trans_refl {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    iso.trans (refl target) = iso := by
  apply MoleculeDataIso.ext
  exact RawIncidenceIso.trans_refl iso.incidenceIso

@[simp] theorem symm_symm {source target : MoleculeData}
    (iso : MoleculeDataIso source target) : iso.symm.symm = iso := by
  apply MoleculeDataIso.ext
  exact RawIncidenceIso.symm_symm iso.incidenceIso

@[simp] theorem trans_symm {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    iso.trans iso.symm = refl source := by
  apply MoleculeDataIso.ext
  exact RawIncidenceIso.trans_symm iso.incidenceIso

@[simp] theorem symm_trans {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    iso.symm.trans iso = refl target := by
  apply MoleculeDataIso.ext
  exact RawIncidenceIso.symm_trans iso.incidenceIso

@[simp] theorem trans_assoc {first second third fourth : MoleculeData}
    (firstIso : MoleculeDataIso first second)
    (secondIso : MoleculeDataIso second third)
    (thirdIso : MoleculeDataIso third fourth) :
    (firstIso.trans secondIso).trans thirdIso =
      firstIso.trans (secondIso.trans thirdIso) := by
  apply MoleculeDataIso.ext
  exact RawIncidenceIso.trans_assoc firstIso.incidenceIso
    secondIso.incidenceIso thirdIso.incidenceIso

@[simp] theorem refl_incidenceIso_atom_apply (data : MoleculeData)
    (atom : data.incidence.Atom) :
    (refl data).incidenceIso.atomEquiv atom = atom :=
  rfl

@[simp] theorem trans_incidenceIso_atom_apply
    {first second third : MoleculeData}
    (left : MoleculeDataIso first second)
    (right : MoleculeDataIso second third) (atom : first.incidence.Atom) :
    (left.trans right).incidenceIso.atomEquiv atom =
      right.incidenceIso.atomEquiv (left.incidenceIso.atomEquiv atom) :=
  rfl

@[simp] theorem trans_incidenceIso_edge_apply
    {first second third : MoleculeData}
    (left : MoleculeDataIso first second)
    (right : MoleculeDataIso second third) (edge : first.incidence.Edge) :
    (left.trans right).incidenceIso.edgeEquiv edge =
      right.incidenceIso.edgeEquiv (left.incidenceIso.edgeEquiv edge) :=
  rfl

@[simp] theorem trans_incidenceIso_port_apply
    {first second third : MoleculeData}
    (left : MoleculeDataIso first second)
    (right : MoleculeDataIso second third) (port : first.incidence.Port) :
    (left.trans right).incidenceIso.portEquiv port =
      right.incidenceIso.portEquiv (left.incidenceIso.portEquiv port) :=
  rfl

@[simp] theorem trans_incidenceIso_line_apply
    {first second third : MoleculeData}
    (left : MoleculeDataIso first second)
    (right : MoleculeDataIso second third) (line : first.incidence.Line) :
    (left.trans right).incidenceIso.lineEquiv line =
      right.incidenceIso.lineEquiv (left.incidenceIso.lineEquiv line) :=
  rfl

@[simp] theorem trans_incidenceIso_link_apply
    {first second third : MoleculeData}
    (left : MoleculeDataIso first second)
    (right : MoleculeDataIso second third) (link : first.incidence.Link) :
    (left.trans right).incidenceIso.linkEquiv link =
      right.incidenceIso.linkEquiv (left.incidenceIso.linkEquiv link) :=
  rfl

/-! ### Exact layer and initial-link transport -/

theorem ellLo_eq {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    source.layers.bounds.ellLo = target.layers.bounds.ellLo :=
  congrArg LayerBounds.ellLo iso.bounds_eq

theorem ellHi_eq {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    source.layers.bounds.ellHi = target.layers.bounds.ellHi :=
  congrArg LayerBounds.ellHi iso.bounds_eq

/-- The numerical atom-layer law in `MoleculeDataIso` is exact equality of
the dependent physical-layer values after transport across `bounds_eq`. -/
theorem atomLayer_exact {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (atom : source.incidence.Atom) :
    target.layers.atomLayer (iso.incidenceIso.atomEquiv atom) =
      AtomLayer.cast iso.bounds_eq (source.layers.atomLayer atom) := by
  apply Subtype.ext
  exact (iso.atomLayer_map atom).trans
    (AtomLayer.val_cast iso.bounds_eq (source.layers.atomLayer atom)).symm

/-- Exact start-layer equality after transport across `bounds_eq`. -/
theorem startLayer_exact {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (line : source.incidence.Line) :
    target.layers.startLayer (iso.incidenceIso.lineEquiv line) =
      AtomLayer.cast iso.bounds_eq (source.layers.startLayer line) := by
  apply Subtype.ext
  exact (iso.startLayer_map line).trans
    (AtomLayer.val_cast iso.bounds_eq (source.layers.startLayer line)).symm

/-- The finish-layer code law is exact equality of the dependent finish
values after transport across `bounds_eq`. -/
theorem finishLayer_exact {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (line : source.incidence.Line) :
    target.layers.finishLayer (iso.incidenceIso.lineEquiv line) =
      FinishLayer.cast iso.bounds_eq (source.layers.finishLayer line) := by
  apply FinishLayer.exactCode_injective
  exact (iso.finishLayer_map line).trans
    (FinishLayer.exactCode_cast iso.bounds_eq
      (source.layers.finishLayer line)).symm

theorem isRootLine_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (line : source.incidence.Line) :
    target.layers.IsRootLine (iso.incidenceIso.lineEquiv line) ↔
      source.layers.IsRootLine line := by
  unfold LayerData.IsRootLine
  rw [iso.finishLayer_exact]
  exact FinishLayer.cast_eq_rootSentinel_iff iso.bounds_eq
    (source.layers.finishLayer line)

theorem lineOccursAt_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (line : source.incidence.Line)
    (layer : AtomLayer source.layers.bounds) :
    target.layers.LineOccursAt (iso.incidenceIso.lineEquiv line)
        (AtomLayer.cast iso.bounds_eq layer) ↔
      source.layers.LineOccursAt line layer := by
  unfold LayerData.LineOccursAt
  rw [iso.startLayer_exact, iso.finishLayer_exact]
  simp only [AtomLayer.val_cast, FinishLayer.contains_cast]

theorem lineCrossesAt_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (line : source.incidence.Line)
    (layer : AtomLayer source.layers.bounds) :
    target.layers.LineCrossesAt (iso.incidenceIso.lineEquiv line)
        (AtomLayer.cast iso.bounds_eq layer) ↔
      source.layers.LineCrossesAt line layer := by
  unfold LayerData.LineCrossesAt
  rw [iso.startLayer_exact, iso.finishLayer_exact]
  simp only [AtomLayer.val_cast, FinishLayer.strictlyAfter_cast]

theorem bottomEndStartLayer_map {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (endEdge : source.incidence.BottomEnd) :
    (target.layers.startLayerOfBottomEnd
        (iso.incidenceIso.bottomEndEquiv endEdge)).1 =
      (source.layers.startLayerOfBottomEnd endEdge).1 := by
  unfold LayerData.startLayerOfBottomEnd
  rw [RawIncidenceIso.coe_bottomEndEquiv,
    iso.incidenceIso.lineOfEdge_map, iso.startLayer_map]

theorem endIncident_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (link : source.incidence.Link)
    (endEdge : source.incidence.BottomEnd) :
    target.links.EndIncident (iso.incidenceIso.linkEquiv link)
        (iso.incidenceIso.bottomEndEquiv endEdge) ↔
      source.links.EndIncident link endEdge := by
  unfold InitialLinkData.EndIncident
  rw [iso.linkEnds_map, Sym2.mem_map]
  constructor
  · rintro ⟨sourceEnd, hmem, hEq⟩
    have : sourceEnd = endEdge :=
      iso.incidenceIso.bottomEndEquiv.injective hEq
    simpa [this] using hmem
  · intro hmem
    exact ⟨endEdge, hmem, rfl⟩

theorem bottomEndStartsAtOne {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    {endEdge : source.incidence.BottomEnd}
    (h : InitialLinkData.BottomEndStartsAtOne source.layers endEdge) :
    InitialLinkData.BottomEndStartsAtOne target.layers
      (iso.incidenceIso.bottomEndEquiv endEdge) := by
  unfold InitialLinkData.BottomEndStartsAtOne at h ⊢
  exact (iso.bottomEndStartLayer_map endEdge).trans h

theorem linkStartsAtOne {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {link : source.incidence.Link}
    (h : source.links.LinkStartsAtOne source.layers link) :
    target.links.LinkStartsAtOne target.layers
      (iso.incidenceIso.linkEquiv link) := by
  intro targetEnd hIncident
  let sourceEnd := iso.incidenceIso.bottomEndEquiv.symm targetEnd
  have htargetEnd : iso.incidenceIso.bottomEndEquiv sourceEnd = targetEnd :=
    iso.incidenceIso.bottomEndEquiv.apply_symm_apply targetEnd
  have hSourceIncident : source.links.EndIncident link sourceEnd :=
    (iso.endIncident_iff link sourceEnd).mp (by simpa [htargetEnd] using hIncident)
  have hStart := iso.bottomEndStartsAtOne (h sourceEnd hSourceIncident)
  simpa [htargetEnd] using hStart

theorem initialLinkWellFormed {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (h : source.links.WellFormed source.layers) :
    target.links.WellFormed target.layers where
  linkEnds_injective := by
    intro firstLink secondLink hEnds
    let sourceFirst := iso.incidenceIso.linkEquiv.symm firstLink
    let sourceSecond := iso.incidenceIso.linkEquiv.symm secondLink
    have hFirst : iso.incidenceIso.linkEquiv sourceFirst = firstLink :=
      iso.incidenceIso.linkEquiv.apply_symm_apply firstLink
    have hSecond : iso.incidenceIso.linkEquiv sourceSecond = secondLink :=
      iso.incidenceIso.linkEquiv.apply_symm_apply secondLink
    have hMapped :
        Sym2.map iso.incidenceIso.bottomEndEquiv
            (source.links.linkEnds sourceFirst) =
          Sym2.map iso.incidenceIso.bottomEndEquiv
            (source.links.linkEnds sourceSecond) := by
      rw [← iso.linkEnds_map sourceFirst, ← iso.linkEnds_map sourceSecond,
        hFirst, hSecond, hEnds]
    have hSourceEnds : source.links.linkEnds sourceFirst =
        source.links.linkEnds sourceSecond :=
      Sym2.map.injective iso.incidenceIso.bottomEndEquiv.injective hMapped
    have hSourceLink : sourceFirst = sourceSecond :=
      h.linkEnds_injective hSourceEnds
    rw [← hFirst, ← hSecond, hSourceLink]
  ellLo_eq_one targetLink := by
    let sourceLink := iso.incidenceIso.linkEquiv.symm targetLink
    rw [← iso.ellLo_eq]
    exact h.ellLo_eq_one sourceLink
  endpoints_start_at_one targetLink := by
    let sourceLink := iso.incidenceIso.linkEquiv.symm targetLink
    have htarget : iso.incidenceIso.linkEquiv sourceLink = targetLink :=
      iso.incidenceIso.linkEquiv.apply_symm_apply targetLink
    simpa [htarget] using iso.linkStartsAtOne (h.endpoints_start_at_one sourceLink)

theorem initialLinkWellFormed_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    target.links.WellFormed target.layers ↔
      source.links.WellFormed source.layers :=
  ⟨iso.symm.initialLinkWellFormed, iso.initialLinkWellFormed⟩

theorem parentLayer_map {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    {parent child : source.incidence.Atom}
    (hLayers : source.layers.ParentLayersMonotone)
    (hParent : source.incidence.Parent parent child) :
    (target.layers.atomLayer (iso.incidenceIso.atomEquiv child)).1 ≤
      (target.layers.atomLayer (iso.incidenceIso.atomEquiv parent)).1 := by
  rw [iso.atomLayer_map, iso.atomLayer_map]
  exact hLayers hParent

theorem parentLayersMonotone {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (h : source.layers.ParentLayersMonotone) :
    target.layers.ParentLayersMonotone := by
  intro targetParent targetChild hParent
  let sourceParent := iso.incidenceIso.atomEquiv.symm targetParent
  let sourceChild := iso.incidenceIso.atomEquiv.symm targetChild
  have hSourceParent : source.incidence.Parent sourceParent sourceChild := by
    have hmap := iso.incidenceIso.symm.parent hParent
    simpa [sourceParent, sourceChild, RawIncidenceIso.symm] using hmap
  have hMapped := iso.parentLayer_map h hSourceParent
  have hParentEq : iso.incidenceIso.atomEquiv sourceParent = targetParent :=
    iso.incidenceIso.atomEquiv.apply_symm_apply targetParent
  have hChildEq : iso.incidenceIso.atomEquiv sourceChild = targetChild :=
    iso.incidenceIso.atomEquiv.apply_symm_apply targetChild
  simpa [hParentEq, hChildEq] using hMapped

theorem atomWithinLifespan_map {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    {atom : source.incidence.Atom} {line : source.incidence.Line}
    (h : (source.layers.startLayer line).1 ≤
          (source.layers.atomLayer atom).1 ∧
        (source.layers.finishLayer line).Contains
          (source.layers.atomLayer atom)) :
    (target.layers.startLayer (iso.incidenceIso.lineEquiv line)).1 ≤
          (target.layers.atomLayer (iso.incidenceIso.atomEquiv atom)).1 ∧
        (target.layers.finishLayer (iso.incidenceIso.lineEquiv line)).Contains
          (target.layers.atomLayer (iso.incidenceIso.atomEquiv atom)) := by
  constructor
  · rw [iso.startLayer_map, iso.atomLayer_map]
    exact h.1
  · rw [iso.finishLayer_exact, iso.atomLayer_exact]
    exact (FinishLayer.contains_cast iso.bounds_eq
      (source.layers.finishLayer line) (source.layers.atomLayer atom)).2 h.2

theorem atomsWithinLifespans {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (h : source.layers.AtomsWithinLifespans) :
    target.layers.AtomsWithinLifespans := by
  intro targetAtom targetLine hOnLine
  let sourceAtom := iso.incidenceIso.atomEquiv.symm targetAtom
  let sourceLine := iso.incidenceIso.lineEquiv.symm targetLine
  have hSourceOnLine : source.incidence.AtomOnLine sourceAtom sourceLine := by
    have hmap := iso.incidenceIso.symm.atomOnLine hOnLine
    simpa [sourceAtom, sourceLine, RawIncidenceIso.symm] using hmap
  have hMapped := iso.atomWithinLifespan_map (h hSourceOnLine)
  have hAtomEq : iso.incidenceIso.atomEquiv sourceAtom = targetAtom :=
    iso.incidenceIso.atomEquiv.apply_symm_apply targetAtom
  have hLineEq : iso.incidenceIso.lineEquiv sourceLine = targetLine :=
    iso.incidenceIso.lineEquiv.apply_symm_apply targetLine
  simpa [hAtomEq, hLineEq] using hMapped

theorem layerWellFormed {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (h : source.layers.WellFormed) : target.layers.WellFormed where
  parentLayersMonotone := iso.parentLayersMonotone h.parentLayersMonotone
  atomsWithinLifespans := iso.atomsWithinLifespans h.atomsWithinLifespans

theorem layerWellFormed_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    target.layers.WellFormed ↔ source.layers.WellFormed :=
  ⟨iso.symm.layerWellFormed, iso.layerWellFormed⟩

/-- Every clause in the combined Definition 3.1 certificate transports under
the exact molecule-structure isomorphism. -/
theorem wellFormed {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (h : source.WellFormed) :
    target.WellFormed where
  linePathWellFormed :=
    iso.incidenceIso.linePathWellFormed h.linePathWellFormed
  atomsHaveTwoTopPorts :=
    iso.incidenceIso.atomsHaveTwoTopPorts h.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts :=
    iso.incidenceIso.atomsHaveTwoBottomPorts h.atomsHaveTwoBottomPorts
  parentAcyclic := iso.incidenceIso.parentAcyclic h.parentAcyclic
  layerWellFormed := iso.layerWellFormed h.layerWellFormed
  initialLinkWellFormed :=
    iso.initialLinkWellFormed h.initialLinkWellFormed

theorem wellFormed_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    target.WellFormed ↔ source.WellFormed :=
  ⟨iso.symm.wellFormed, iso.wellFormed⟩

theorem isFull_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    target.IsFull ↔ source.IsFull :=
  iso.incidenceIso.isFull_iff

theorem isCMolecule_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    target.IsCMolecule ↔ source.IsCMolecule :=
  iso.incidenceIso.isCMolecule_iff

theorem atomNumber_eq {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    target.incidence.atomNumber = source.incidence.atomNumber :=
  iso.incidenceIso.atomNumber_eq

theorem particleLineNumber_eq {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    target.incidence.particleLineNumber =
      source.incidence.particleLineNumber :=
  iso.incidenceIso.particleLineNumber_eq

/-- Root particle-line identities are carried bijectively because exact
finish-layer preservation reflects the root sentinel. -/
def rootLineEquiv {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    RootLine source.layers ≃ RootLine target.layers where
  toFun line := ⟨iso.incidenceIso.lineEquiv line.1,
    (iso.isRootLine_iff line.1).2 line.2⟩
  invFun line := ⟨iso.incidenceIso.lineEquiv.symm line.1, by
    let sourceLine := iso.incidenceIso.lineEquiv.symm line.1
    have htarget : iso.incidenceIso.lineEquiv sourceLine = line.1 :=
      iso.incidenceIso.lineEquiv.apply_symm_apply line.1
    exact (iso.isRootLine_iff sourceLine).mp (by simpa [htarget] using line.2)⟩
  left_inv line := by ext; simp
  right_inv line := by ext; simp

theorem rootLineNumber_eq {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    target.layers.rootLineNumber = source.layers.rootLineNumber := by
  simpa only [fintypeCard_rootLine] using
    (Fintype.card_congr iso.rootLineEquiv).symm

/-! ### The Definition 3.3 labeling boundary -/

/-- Carry a physical labeling along a carrier isomorphism.  This changes the
internal line identities but preserves every physical label. -/
def transportLabeling {source target : MoleculeData} {ι : Type*}
    (iso : MoleculeDataIso source target)
    (labels : LineLabeling source.incidence ι) :
    LineLabeling target.incidence ι where
  toEmbedding := iso.incidenceIso.lineEquiv.symm.toEmbedding.trans
    labels.toEmbedding

@[simp] theorem transportLabeling_apply_map
    {source target : MoleculeData} {ι : Type*}
    (iso : MoleculeDataIso source target)
    (labels : LineLabeling source.incidence ι)
    (line : source.incidence.Line) :
    iso.transportLabeling labels (iso.incidenceIso.lineEquiv line) =
      labels line := by
  simp [transportLabeling]

theorem rootEquivalent_transport_iff
    {source target : MoleculeData} {ι : Type*}
    (iso : MoleculeDataIso source target)
    (left right : LineLabeling source.incidence ι) :
    RootEquivalent target.layers (iso.transportLabeling left)
        (iso.transportLabeling right) ↔
      RootEquivalent source.layers left right := by
  constructor
  · intro h line hRoot
    have hTargetRoot : target.layers.IsRootLine
        (iso.incidenceIso.lineEquiv line) :=
      (iso.isRootLine_iff line).2 hRoot
    simpa using h (iso.incidenceIso.lineEquiv line) hTargetRoot
  · intro h targetLine hRoot
    let sourceLine := iso.incidenceIso.lineEquiv.symm targetLine
    have htarget : iso.incidenceIso.lineEquiv sourceLine = targetLine :=
      iso.incidenceIso.lineEquiv.apply_symm_apply targetLine
    have hSourceRoot : source.layers.IsRootLine sourceLine :=
      (iso.isRootLine_iff sourceLine).mp (by simpa [htarget] using hRoot)
    have hLabels := h sourceLine hSourceRoot
    simpa [transportLabeling, sourceLine] using hLabels

end MoleculeDataIso

end Boltzmann.Molecule
