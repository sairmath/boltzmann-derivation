module

public import Boltzmann.Molecule.LinePath
public import Mathlib.Logic.Equiv.Set

/-!
# Full edge carriers from exact port-edge kernels and empty-edge carriers

A complete port equivalence whose kernel is exactly port-to-edge equality
recovers all nonempty edges by their actual incident-port fibers. The
separate full empty-edge equivalence then recovers every edge through the
explicit empty/nonempty carrier partition. Each kernel direction and the
empty-edge equivalence are displayed hypotheses: this general construction
does not assert that a particular cutting or gluing supplies them.

Source: the exact port arities of Definition 3.1(1b),(1c), printed pages
25--26. Every original edge identity is preserved, including parallel bonds
and port-free empty edges. No total cardinality comparison is used. In
particular this construction does NOT infer fixed/free end status from
port counts, or assert an edge-form or complete-incidence isomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- A genuine edge is nonempty exactly when it has an actual incident port. -/
theorem edge_ne_emptyEnd_iff_exists_port (M : RawIncidence)
    (h : M.LinePathWellFormed) (edge : M.Edge) :
    M.edgeForm edge ≠ .emptyEnd ↔ ∃ port : M.Port, M.portEdge port = edge := by
  constructor
  · intro nonempty
    have positive : 0 < (M.portsOfEdge edge).card := by
      cases form : M.edgeForm edge with
      | bond => rw [h.bondOrientation.bondsHaveTwoPorts edge form]; decide
      | nonemptyEnd status => rw [h.nonemptyEndArity edge status form]; decide
      | emptyEnd => exact False.elim (nonempty form)
    obtain ⟨port, member⟩ := Finset.card_pos.mp positive
    exact ⟨port, (M.mem_portsOfEdge edge port).mp member⟩
  · rintro ⟨port, incident⟩ empty
    have member := (M.mem_portsOfEdge edge port).mpr incident
    rw [M.portsOfEdge_eq_empty_of_emptyEnd h.emptyEndArity empty] at member
    simp only [Finset.notMem_empty] at member

/-- A port's actual edge cannot have the empty-end form. -/
theorem portEdge_ne_emptyEnd (M : RawIncidence)
    (h : M.LinePathWellFormed) (port : M.Port) :
    M.edgeForm (M.portEdge port) ≠ .emptyEnd :=
  (M.edge_ne_emptyEnd_iff_exists_port h _).mpr ⟨port, rfl⟩

private def chooseNonemptyEdgePort (M : RawIncidence)
    (h : M.LinePathWellFormed)
    (edge : {edge : M.Edge // M.edgeForm edge ≠ .emptyEnd}) : M.Port :=
  Classical.choose ((M.edge_ne_emptyEnd_iff_exists_port h edge.1).mp edge.2)

private theorem chooseNonemptyEdgePort_spec (M : RawIncidence)
    (h : M.LinePathWellFormed)
    (edge : {edge : M.Edge // M.edgeForm edge ≠ .emptyEnd}) :
    M.portEdge (chooseNonemptyEdgePort M h edge) = edge.1 :=
  Classical.choose_spec ((M.edge_ne_emptyEnd_iff_exists_port h edge.1).mp edge.2)

/-- Complete nonempty edge equivalence from the displayed exact two-way
port-edge kernel. The inverse recovers genuine incident fibers. -/
def nonemptyEdgeEquivOfPortKernel (source target : RawIncidence)
    (sourcePath : source.LinePathWellFormed) (targetPath : target.LinePathWellFormed)
    (portEquiv : source.Port ≃ target.Port)
    (kernel : ∀ first second : source.Port,
      source.portEdge first = source.portEdge second ↔
        target.portEdge (portEquiv first) = target.portEdge (portEquiv second)) :
    {edge : source.Edge // source.edgeForm edge ≠ .emptyEnd} ≃
      {edge : target.Edge // target.edgeForm edge ≠ .emptyEnd} := by
  let map (edge : {edge : source.Edge // source.edgeForm edge ≠ .emptyEnd}) :
      {edge : target.Edge // target.edgeForm edge ≠ .emptyEnd} :=
    ⟨target.portEdge (portEquiv (chooseNonemptyEdgePort source sourcePath edge)),
      target.portEdge_ne_emptyEnd targetPath _⟩
  apply Equiv.ofBijective map
  constructor
  · intro first second same
    apply Subtype.ext
    have incident := (kernel
      (chooseNonemptyEdgePort source sourcePath first)
      (chooseNonemptyEdgePort source sourcePath second)).mpr
        (congrArg Subtype.val same)
    simpa only [chooseNonemptyEdgePort_spec] using incident
  · intro edge
    let port := portEquiv.symm (chooseNonemptyEdgePort target targetPath edge)
    let original : {edge : source.Edge // source.edgeForm edge ≠ .emptyEnd} :=
      ⟨source.portEdge port, source.portEdge_ne_emptyEnd sourcePath port⟩
    refine ⟨original, Subtype.ext ?_⟩
    change target.portEdge (portEquiv (chooseNonemptyEdgePort source sourcePath original)) =
      edge.1
    calc
      _ = target.portEdge (portEquiv port) := (kernel _ _).mp
        (chooseNonemptyEdgePort_spec source sourcePath original)
      _ = edge.1 := by
        change target.portEdge (portEquiv
          (portEquiv.symm (chooseNonemptyEdgePort target targetPath edge))) = edge.1
        rw [Equiv.apply_symm_apply]
        exact chooseNonemptyEdgePort_spec target targetPath edge

/-- Every incident source port is mapped to its exact target edge, independent
of the representative port selected to define the nonempty-edge map. -/
theorem nonemptyEdgeEquivOfPortKernel_portEdge (source target : RawIncidence)
    (sourcePath : source.LinePathWellFormed) (targetPath : target.LinePathWellFormed)
    (portEquiv : source.Port ≃ target.Port)
    (kernel : ∀ first second : source.Port,
      source.portEdge first = source.portEdge second ↔
        target.portEdge (portEquiv first) = target.portEdge (portEquiv second))
    (port : source.Port) :
    (nonemptyEdgeEquivOfPortKernel source target sourcePath targetPath portEquiv kernel
      ⟨source.portEdge port, source.portEdge_ne_emptyEnd sourcePath port⟩).1 =
        target.portEdge (portEquiv port) := by
  change target.portEdge (portEquiv (chooseNonemptyEdgePort source sourcePath _)) = _
  exact (kernel _ _).mp (chooseNonemptyEdgePort_spec source sourcePath _)

/-- Full edge equivalence from the exact port kernel AND a complete separate
empty-edge equivalence. No empty branch is discarded or reconstructed by count. -/
def edgeEquivOfPortKernelAndEmptyEdges (source target : RawIncidence)
    (sourcePath : source.LinePathWellFormed) (targetPath : target.LinePathWellFormed)
    (portEquiv : source.Port ≃ target.Port)
    (kernel : ∀ first second : source.Port,
      source.portEdge first = source.portEdge second ↔
        target.portEdge (portEquiv first) = target.portEdge (portEquiv second))
    (emptyEquiv : {edge : source.Edge // source.edgeForm edge = .emptyEnd} ≃
      {edge : target.Edge // target.edgeForm edge = .emptyEnd}) : source.Edge ≃ target.Edge :=
  (Equiv.sumCompl (fun edge : source.Edge => source.edgeForm edge = .emptyEnd)).symm.trans
    ((Equiv.sumCongr emptyEquiv
      (nonemptyEdgeEquivOfPortKernel source target sourcePath targetPath portEquiv kernel)).trans
        (Equiv.sumCompl (fun edge : target.Edge => target.edgeForm edge = .emptyEnd)))

/-- The full carrier equivalence commutes with actual port-to-edge incidence. -/
theorem edgeEquivOfPortKernelAndEmptyEdges_portEdge (source target : RawIncidence)
    (sourcePath : source.LinePathWellFormed) (targetPath : target.LinePathWellFormed)
    (portEquiv : source.Port ≃ target.Port)
    (kernel : ∀ first second : source.Port,
      source.portEdge first = source.portEdge second ↔
        target.portEdge (portEquiv first) = target.portEdge (portEquiv second))
    (emptyEquiv : {edge : source.Edge // source.edgeForm edge = .emptyEnd} ≃
      {edge : target.Edge // target.edgeForm edge = .emptyEnd})
    (port : source.Port) :
    edgeEquivOfPortKernelAndEmptyEdges source target sourcePath targetPath portEquiv kernel
      emptyEquiv (source.portEdge port) = target.portEdge (portEquiv port) := by
  simp only [edgeEquivOfPortKernelAndEmptyEdges, Equiv.trans_apply,
    Equiv.sumCompl_symm_apply_of_neg
      (p := fun edge : source.Edge => source.edgeForm edge = .emptyEnd)
      (source.portEdge_ne_emptyEnd sourcePath port),
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
  exact nonemptyEdgeEquivOfPortKernel_portEdge source target sourcePath targetPath portEquiv kernel port

/-- On every actual empty source edge, the full map is precisely the supplied
complete empty-edge equivalence, not an independently chosen empty edge. -/
theorem edgeEquivOfPortKernelAndEmptyEdges_empty (source target : RawIncidence)
    (sourcePath : source.LinePathWellFormed) (targetPath : target.LinePathWellFormed)
    (portEquiv : source.Port ≃ target.Port)
    (kernel : ∀ first second : source.Port,
      source.portEdge first = source.portEdge second ↔
        target.portEdge (portEquiv first) = target.portEdge (portEquiv second))
    (emptyEquiv : {edge : source.Edge // source.edgeForm edge = .emptyEnd} ≃
      {edge : target.Edge // target.edgeForm edge = .emptyEnd})
    (edge : {edge : source.Edge // source.edgeForm edge = .emptyEnd}) :
    edgeEquivOfPortKernelAndEmptyEdges source target sourcePath targetPath portEquiv kernel
      emptyEquiv edge.1 = (emptyEquiv edge).1 := by
  simp only [edgeEquivOfPortKernelAndEmptyEdges, Equiv.trans_apply,
    Equiv.sumCompl_symm_apply_of_pos
      (p := fun edge : source.Edge => source.edgeForm edge = .emptyEnd) edge.2,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]

end

end Boltzmann.Molecule.RawIncidence
