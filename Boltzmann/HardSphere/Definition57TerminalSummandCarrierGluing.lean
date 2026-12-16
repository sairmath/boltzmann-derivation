module

public import Boltzmann.HardSphere.Definition57DisjointUnionTerminalReconstruction

/-!
# Terminal summand carriers inside a Definition 5.7 disjoint union

This module identifies every deleted-cluster carrier of either terminal
summand with the corresponding fiber over its injected deleted cluster in the
canonical terminal disjoint union.  Each equivalence computes to the actual
raw-incidence injection.  The construction is independent of source-deletion
map coherence and therefore does not assert a complete exact-cluster
reconstruction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Definition57TerminalReconstruction

noncomputable section

/-! ## Atoms -/

/-- A left atom belongs to a left injected deleted cluster exactly when it
belongs to the source cluster. -/
theorem definition57AtomBelongsToTerminalDisjointUnionCluster_inl_iff
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster)
    (atom : left.incidence.Atom) :
    Definition57AtomBelongsToDeletedTargetCluster
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster)
        (RawIncidence.inlAtom left.incidence right.incidence atom) ↔
      Definition57AtomBelongsToDeletedTargetCluster left cluster atom := by
  change
    (∃ unionPort :
        (RawIncidence.disjointUnion left.incidence right.incidence).Port,
      (RawIncidence.disjointUnion left.incidence right.incidence).portAtom
          unionPort =
        RawIncidence.inlAtom left.incidence right.incidence atom ∧
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge
          ((RawIncidence.disjointUnion left.incidence right.incidence
            ).portEdge unionPort) =
        RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster) ↔
      Definition57AtomBelongsToDeletedTargetCluster left cluster atom
  constructor
  · rintro ⟨unionPort, hAtom, hCluster⟩
    apply RawIncidence.disjointUnion_port_cases
        left.incidence right.incidence
        (fun unionPort =>
          (RawIncidence.disjointUnion left.incidence right.incidence).portAtom
              unionPort =
              RawIncidence.inlAtom left.incidence right.incidence atom →
            (RawIncidence.disjointUnion left.incidence right.incidence
              ).deletedClusterOfEdge
                ((RawIncidence.disjointUnion left.incidence right.incidence
                  ).portEdge unionPort) =
              RawIncidence.disjointUnionDeletedClusterInl
                left.incidence right.incidence cluster →
            Definition57AtomBelongsToDeletedTargetCluster left cluster atom)
    · intro sourcePort hSourceAtom hSourceCluster
      rw [RawIncidence.disjointUnion_portAtom_inl] at hSourceAtom
      rw [RawIncidence.disjointUnion_portEdge_inl] at hSourceCluster
      refine ⟨sourcePort, ?_, ?_⟩
      · exact (RawIncidence.inlAtom left.incidence right.incidence).injective
          hSourceAtom
      · apply (RawIncidence.disjointUnionDeletedClusterInl_injective
          left.incidence right.incidence)
        simpa using hSourceCluster
    · intro sourcePort hSourceAtom _
      rw [RawIncidence.disjointUnion_portAtom_inr] at hSourceAtom
      exact False.elim
        (RawIncidence.inlAtom_ne_inrAtom left.incidence right.incidence
          atom (right.incidence.portAtom sourcePort) hSourceAtom.symm)
    · exact hAtom
    · exact hCluster
  · rintro ⟨sourcePort, hAtom, hCluster⟩
    refine ⟨RawIncidence.inlPort left.incidence right.incidence sourcePort,
      ?_, ?_⟩
    · rw [RawIncidence.disjointUnion_portAtom_inl, hAtom]
    · rw [RawIncidence.disjointUnion_portEdge_inl,
        ← RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge,
        hCluster]

/-- A right atom cannot belong to a left injected deleted cluster. -/
theorem definition57AtomBelongsToTerminalDisjointUnionCluster_inr_not_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster)
    (atom : right.incidence.Atom) :
    ¬ Definition57AtomBelongsToDeletedTargetCluster
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster)
        (RawIncidence.inrAtom left.incidence right.incidence atom) := by
  change ¬ ∃ unionPort :
      (RawIncidence.disjointUnion left.incidence right.incidence).Port,
    (RawIncidence.disjointUnion left.incidence right.incidence).portAtom
        unionPort =
      RawIncidence.inrAtom left.incidence right.incidence atom ∧
    (RawIncidence.disjointUnion left.incidence right.incidence
      ).deletedClusterOfEdge
        ((RawIncidence.disjointUnion left.incidence right.incidence
          ).portEdge unionPort) =
      RawIncidence.disjointUnionDeletedClusterInl
        left.incidence right.incidence cluster
  rintro ⟨unionPort, hAtom, hCluster⟩
  apply RawIncidence.disjointUnion_port_cases
      left.incidence right.incidence
      (fun unionPort =>
        (RawIncidence.disjointUnion left.incidence right.incidence).portAtom
            unionPort =
            RawIncidence.inrAtom left.incidence right.incidence atom →
          (RawIncidence.disjointUnion left.incidence right.incidence
            ).deletedClusterOfEdge
              ((RawIncidence.disjointUnion left.incidence right.incidence
                ).portEdge unionPort) =
            RawIncidence.disjointUnionDeletedClusterInl
              left.incidence right.incidence cluster → False)
  · intro sourcePort hSourceAtom _
    rw [RawIncidence.disjointUnion_portAtom_inl] at hSourceAtom
    exact RawIncidence.inlAtom_ne_inrAtom left.incidence right.incidence
      (left.incidence.portAtom sourcePort) atom hSourceAtom
  · intro sourcePort _ hSourceCluster
    rw [RawIncidence.disjointUnion_portEdge_inr] at hSourceCluster
    exact RawIncidence.disjointUnionDeletedClusterInl_ne_inr
      left.incidence right.incidence cluster
      (right.incidence.deletedClusterOfEdge
        (right.incidence.portEdge sourcePort)) (by
          simpa using hSourceCluster.symm)
  · exact hAtom
  · exact hCluster

/-- A right atom belongs to a right injected deleted cluster exactly when it
belongs to the source cluster. -/
theorem definition57AtomBelongsToTerminalDisjointUnionCluster_inr_iff
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster)
    (atom : right.incidence.Atom) :
    Definition57AtomBelongsToDeletedTargetCluster
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster)
        (RawIncidence.inrAtom left.incidence right.incidence atom) ↔
      Definition57AtomBelongsToDeletedTargetCluster right cluster atom := by
  change
    (∃ unionPort :
        (RawIncidence.disjointUnion left.incidence right.incidence).Port,
      (RawIncidence.disjointUnion left.incidence right.incidence).portAtom
          unionPort =
        RawIncidence.inrAtom left.incidence right.incidence atom ∧
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge
          ((RawIncidence.disjointUnion left.incidence right.incidence
            ).portEdge unionPort) =
        RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster) ↔
      Definition57AtomBelongsToDeletedTargetCluster right cluster atom
  constructor
  · rintro ⟨unionPort, hAtom, hCluster⟩
    apply RawIncidence.disjointUnion_port_cases
        left.incidence right.incidence
        (fun unionPort =>
          (RawIncidence.disjointUnion left.incidence right.incidence).portAtom
              unionPort =
              RawIncidence.inrAtom left.incidence right.incidence atom →
            (RawIncidence.disjointUnion left.incidence right.incidence
              ).deletedClusterOfEdge
                ((RawIncidence.disjointUnion left.incidence right.incidence
                  ).portEdge unionPort) =
              RawIncidence.disjointUnionDeletedClusterInr
                left.incidence right.incidence cluster →
            Definition57AtomBelongsToDeletedTargetCluster right cluster atom)
    · intro sourcePort hSourceAtom _
      rw [RawIncidence.disjointUnion_portAtom_inl] at hSourceAtom
      exact False.elim
        (RawIncidence.inlAtom_ne_inrAtom left.incidence right.incidence
          (left.incidence.portAtom sourcePort) atom hSourceAtom)
    · intro sourcePort hSourceAtom hSourceCluster
      rw [RawIncidence.disjointUnion_portAtom_inr] at hSourceAtom
      rw [RawIncidence.disjointUnion_portEdge_inr] at hSourceCluster
      refine ⟨sourcePort, ?_, ?_⟩
      · exact (RawIncidence.inrAtom left.incidence right.incidence).injective
          hSourceAtom
      · apply (RawIncidence.disjointUnionDeletedClusterInr_injective
          left.incidence right.incidence)
        simpa using hSourceCluster
    · exact hAtom
    · exact hCluster
  · rintro ⟨sourcePort, hAtom, hCluster⟩
    refine ⟨RawIncidence.inrPort left.incidence right.incidence sourcePort,
      ?_, ?_⟩
    · rw [RawIncidence.disjointUnion_portAtom_inr, hAtom]
    · rw [RawIncidence.disjointUnion_portEdge_inr,
        ← RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge,
        hCluster]

/-- A left atom cannot belong to a right injected deleted cluster. -/
theorem definition57AtomBelongsToTerminalDisjointUnionCluster_inl_not_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster)
    (atom : left.incidence.Atom) :
    ¬ Definition57AtomBelongsToDeletedTargetCluster
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster)
        (RawIncidence.inlAtom left.incidence right.incidence atom) := by
  change ¬ ∃ unionPort :
      (RawIncidence.disjointUnion left.incidence right.incidence).Port,
    (RawIncidence.disjointUnion left.incidence right.incidence).portAtom
        unionPort =
      RawIncidence.inlAtom left.incidence right.incidence atom ∧
    (RawIncidence.disjointUnion left.incidence right.incidence
      ).deletedClusterOfEdge
        ((RawIncidence.disjointUnion left.incidence right.incidence
          ).portEdge unionPort) =
      RawIncidence.disjointUnionDeletedClusterInr
        left.incidence right.incidence cluster
  rintro ⟨unionPort, hAtom, hCluster⟩
  apply RawIncidence.disjointUnion_port_cases
      left.incidence right.incidence
      (fun unionPort =>
        (RawIncidence.disjointUnion left.incidence right.incidence).portAtom
            unionPort =
            RawIncidence.inlAtom left.incidence right.incidence atom →
          (RawIncidence.disjointUnion left.incidence right.incidence
            ).deletedClusterOfEdge
              ((RawIncidence.disjointUnion left.incidence right.incidence
                ).portEdge unionPort) =
            RawIncidence.disjointUnionDeletedClusterInr
              left.incidence right.incidence cluster → False)
  · intro sourcePort _ hSourceCluster
    rw [RawIncidence.disjointUnion_portEdge_inl] at hSourceCluster
    exact RawIncidence.disjointUnionDeletedClusterInl_ne_inr
      left.incidence right.incidence
      (left.incidence.deletedClusterOfEdge
        (left.incidence.portEdge sourcePort)) cluster (by
          simpa using hSourceCluster)
  · intro sourcePort hSourceAtom _
    rw [RawIncidence.disjointUnion_portAtom_inr] at hSourceAtom
    exact RawIncidence.inlAtom_ne_inrAtom left.incidence right.incidence
      atom (right.incidence.portAtom sourcePort) hSourceAtom.symm
  · exact hAtom
  · exact hCluster

/-- Deleted-cluster atoms of the left terminal summand are exactly the atoms
of its injected cluster in the canonical terminal union. -/
def definition57TerminalDisjointUnionClusterAtomEquiv_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterAtom left cluster ≃
      Definition57DeletedTargetClusterAtom
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster) :=
  leftSubtypeEquivOfSumEquiv
    (RawIncidence.disjointUnionAtomEquiv left.incidence right.incidence)
    (Definition57AtomBelongsToDeletedTargetCluster left cluster)
    (Definition57AtomBelongsToDeletedTargetCluster
      (MoleculeData.disjointUnionData left right boundsEq)
      (RawIncidence.disjointUnionDeletedClusterInl
        left.incidence right.incidence cluster))
    (definition57AtomBelongsToTerminalDisjointUnionCluster_inl_iff
      left right boundsEq cluster)
    (definition57AtomBelongsToTerminalDisjointUnionCluster_inr_not_inl
      left right boundsEq cluster)

@[simp] theorem definition57TerminalDisjointUnionClusterAtomEquiv_inl_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster)
    (atom : Definition57DeletedTargetClusterAtom left cluster) :
    (definition57TerminalDisjointUnionClusterAtomEquiv_inl
      left right boundsEq cluster atom).1 =
      RawIncidence.inlAtom left.incidence right.incidence atom.1 :=
  rfl

/-- Right-cluster atom counterpart. -/
def definition57TerminalDisjointUnionClusterAtomEquiv_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterAtom right cluster ≃
      Definition57DeletedTargetClusterAtom
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster) :=
  rightSubtypeEquivOfSumEquiv
    (RawIncidence.disjointUnionAtomEquiv left.incidence right.incidence)
    (Definition57AtomBelongsToDeletedTargetCluster right cluster)
    (Definition57AtomBelongsToDeletedTargetCluster
      (MoleculeData.disjointUnionData left right boundsEq)
      (RawIncidence.disjointUnionDeletedClusterInr
        left.incidence right.incidence cluster))
    (definition57AtomBelongsToTerminalDisjointUnionCluster_inr_iff
      left right boundsEq cluster)
    (definition57AtomBelongsToTerminalDisjointUnionCluster_inl_not_inr
      left right boundsEq cluster)

@[simp] theorem definition57TerminalDisjointUnionClusterAtomEquiv_inr_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster)
    (atom : Definition57DeletedTargetClusterAtom right cluster) :
    (definition57TerminalDisjointUnionClusterAtomEquiv_inr
      left right boundsEq cluster atom).1 =
      RawIncidence.inrAtom left.incidence right.incidence atom.1 :=
  rfl

/-! ## Particle lines -/

/-- The exact well-formedness witness used for all line fibers of the
canonical terminal disjoint union. -/
theorem definition57TerminalDisjointUnionWellFormed
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed) :
    (MoleculeData.disjointUnionData left right boundsEq).WellFormed :=
  MoleculeData.disjointUnionData_wellFormed left right boundsEq
    leftWellFormed rightWellFormed

/-- The cluster owner selected from an injected left line is exactly the
injection of its source owner. -/
theorem definition57DeletedTargetClusterOfLine_terminalDisjointUnion_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (line : left.incidence.Line) :
    definition57DeletedTargetClusterOfLine
        (MoleculeData.disjointUnionData left right boundsEq)
        (definition57TerminalDisjointUnionWellFormed left right boundsEq
          leftWellFormed rightWellFormed)
        (RawIncidence.inlLine left.incidence right.incidence line) =
      RawIncidence.disjointUnionDeletedClusterInl
        left.incidence right.incidence
        (definition57DeletedTargetClusterOfLine left leftWellFormed line) := by
  unfold definition57DeletedTargetClusterOfLine
  change
    (RawIncidence.disjointUnion left.incidence right.incidence
      ).deletedClusterOfEdge
        ((definition57TerminalDisjointUnionWellFormed left right boundsEq
          leftWellFormed rightWellFormed).lineEndWellFormed.bottomEndOf
            (RawIncidence.inlLine left.incidence right.incidence line)).1 =
      RawIncidence.disjointUnionDeletedClusterInl
        left.incidence right.incidence
        (left.incidence.deletedClusterOfEdge
          (leftWellFormed.lineEndWellFormed.bottomEndOf line).1)
  have hBottom :
      ((definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed).lineEndWellFormed.bottomEndOf
          (RawIncidence.inlLine left.incidence right.incidence line)).1 =
        RawIncidence.inlEdge left.incidence right.incidence
          (leftWellFormed.lineEndWellFormed.bottomEndOf line).1 := by
    let candidate :
        (MoleculeData.disjointUnionData left right boundsEq).incidence.BottomEnd :=
      RawIncidence.inlBottomEnd left.incidence right.incidence
        (leftWellFormed.lineEndWellFormed.bottomEndOf line)
    have hCandidate :=
      (definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed).lineEndWellFormed
        |>.bottomEndOf_lineOfEdge candidate
    have hLine :
        (MoleculeData.disjointUnionData left right boundsEq).incidence.lineOfEdge
            candidate.1 =
          RawIncidence.inlLine left.incidence right.incidence line := by
      change
        (RawIncidence.disjointUnion left.incidence right.incidence).lineOfEdge
            (RawIncidence.inlEdge left.incidence right.incidence
              (leftWellFormed.lineEndWellFormed.bottomEndOf line).1) =
          RawIncidence.inlLine left.incidence right.incidence line
      rw [RawIncidence.disjointUnion_lineOfEdge_inl,
        leftWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
    rw [hLine] at hCandidate
    exact congrArg Subtype.val hCandidate
  rw [hBottom]
  exact (RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge
    left.incidence right.incidence
    (leftWellFormed.lineEndWellFormed.bottomEndOf line).1).symm

/-- Right-line counterpart. -/
theorem definition57DeletedTargetClusterOfLine_terminalDisjointUnion_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (line : right.incidence.Line) :
    definition57DeletedTargetClusterOfLine
        (MoleculeData.disjointUnionData left right boundsEq)
        (definition57TerminalDisjointUnionWellFormed left right boundsEq
          leftWellFormed rightWellFormed)
        (RawIncidence.inrLine left.incidence right.incidence line) =
      RawIncidence.disjointUnionDeletedClusterInr
        left.incidence right.incidence
        (definition57DeletedTargetClusterOfLine right rightWellFormed line) := by
  unfold definition57DeletedTargetClusterOfLine
  change
    (RawIncidence.disjointUnion left.incidence right.incidence
      ).deletedClusterOfEdge
        ((definition57TerminalDisjointUnionWellFormed left right boundsEq
          leftWellFormed rightWellFormed).lineEndWellFormed.bottomEndOf
            (RawIncidence.inrLine left.incidence right.incidence line)).1 =
      RawIncidence.disjointUnionDeletedClusterInr
        left.incidence right.incidence
        (right.incidence.deletedClusterOfEdge
          (rightWellFormed.lineEndWellFormed.bottomEndOf line).1)
  have hBottom :
      ((definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed).lineEndWellFormed.bottomEndOf
          (RawIncidence.inrLine left.incidence right.incidence line)).1 =
        RawIncidence.inrEdge left.incidence right.incidence
          (rightWellFormed.lineEndWellFormed.bottomEndOf line).1 := by
    let candidate :
        (MoleculeData.disjointUnionData left right boundsEq).incidence.BottomEnd :=
      RawIncidence.inrBottomEnd left.incidence right.incidence
        (rightWellFormed.lineEndWellFormed.bottomEndOf line)
    have hCandidate :=
      (definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed).lineEndWellFormed
        |>.bottomEndOf_lineOfEdge candidate
    have hLine :
        (MoleculeData.disjointUnionData left right boundsEq).incidence.lineOfEdge
            candidate.1 =
          RawIncidence.inrLine left.incidence right.incidence line := by
      change
        (RawIncidence.disjointUnion left.incidence right.incidence).lineOfEdge
            (RawIncidence.inrEdge left.incidence right.incidence
              (rightWellFormed.lineEndWellFormed.bottomEndOf line).1) =
          RawIncidence.inrLine left.incidence right.incidence line
      rw [RawIncidence.disjointUnion_lineOfEdge_inr,
        rightWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
    rw [hLine] at hCandidate
    exact congrArg Subtype.val hCandidate
  rw [hBottom]
  exact (RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge
    left.incidence right.incidence
    (rightWellFormed.lineEndWellFormed.bottomEndOf line).1).symm

/-- Deleted-cluster lines of the left terminal summand are exactly the lines
of its injected cluster in the canonical terminal union. -/
def definition57TerminalDisjointUnionClusterLineEquiv_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterLine left leftWellFormed cluster ≃
      Definition57DeletedTargetClusterLine
        (MoleculeData.disjointUnionData left right boundsEq)
        (definition57TerminalDisjointUnionWellFormed left right boundsEq
          leftWellFormed rightWellFormed)
        (RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster) :=
  leftSubtypeEquivOfSumEquiv
    (RawIncidence.disjointUnionLineEquiv left.incidence right.incidence)
    (fun line => definition57DeletedTargetClusterOfLine
      left leftWellFormed line = cluster)
    (fun line => definition57DeletedTargetClusterOfLine
      (MoleculeData.disjointUnionData left right boundsEq)
      (definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed) line =
      RawIncidence.disjointUnionDeletedClusterInl
        left.incidence right.incidence cluster)
    (fun line => by
      change
        definition57DeletedTargetClusterOfLine
            (MoleculeData.disjointUnionData left right boundsEq)
            (definition57TerminalDisjointUnionWellFormed left right boundsEq
              leftWellFormed rightWellFormed)
            (RawIncidence.inlLine left.incidence right.incidence line) =
              RawIncidence.disjointUnionDeletedClusterInl
                left.incidence right.incidence cluster ↔
          definition57DeletedTargetClusterOfLine left leftWellFormed line =
            cluster
      rw [definition57DeletedTargetClusterOfLine_terminalDisjointUnion_inl
        left right boundsEq leftWellFormed rightWellFormed line]
      exact (RawIncidence.disjointUnionDeletedClusterInl_injective
        left.incidence right.incidence).eq_iff)
    (fun line h =>
      RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence cluster
        (definition57DeletedTargetClusterOfLine right rightWellFormed line)
        (by
          change
            definition57DeletedTargetClusterOfLine
                (MoleculeData.disjointUnionData left right boundsEq)
                (definition57TerminalDisjointUnionWellFormed
                  left right boundsEq leftWellFormed rightWellFormed)
                (RawIncidence.inrLine left.incidence right.incidence line) =
              RawIncidence.disjointUnionDeletedClusterInl
                left.incidence right.incidence cluster at h
          rw [definition57DeletedTargetClusterOfLine_terminalDisjointUnion_inr
            left right boundsEq leftWellFormed rightWellFormed line]
            at h
          exact h.symm))

@[simp] theorem definition57TerminalDisjointUnionClusterLineEquiv_inl_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : left.incidence.DeletedCluster)
    (line : Definition57DeletedTargetClusterLine left leftWellFormed cluster) :
    (definition57TerminalDisjointUnionClusterLineEquiv_inl
      left right boundsEq leftWellFormed rightWellFormed cluster line).1 =
      RawIncidence.inlLine left.incidence right.incidence line.1 :=
  rfl

/-- Right-cluster line counterpart. -/
def definition57TerminalDisjointUnionClusterLineEquiv_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterLine right rightWellFormed cluster ≃
      Definition57DeletedTargetClusterLine
        (MoleculeData.disjointUnionData left right boundsEq)
        (definition57TerminalDisjointUnionWellFormed left right boundsEq
          leftWellFormed rightWellFormed)
        (RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster) :=
  rightSubtypeEquivOfSumEquiv
    (RawIncidence.disjointUnionLineEquiv left.incidence right.incidence)
    (fun line => definition57DeletedTargetClusterOfLine
      right rightWellFormed line = cluster)
    (fun line => definition57DeletedTargetClusterOfLine
      (MoleculeData.disjointUnionData left right boundsEq)
      (definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed) line =
      RawIncidence.disjointUnionDeletedClusterInr
        left.incidence right.incidence cluster)
    (fun line => by
      change
        definition57DeletedTargetClusterOfLine
            (MoleculeData.disjointUnionData left right boundsEq)
            (definition57TerminalDisjointUnionWellFormed left right boundsEq
              leftWellFormed rightWellFormed)
            (RawIncidence.inrLine left.incidence right.incidence line) =
              RawIncidence.disjointUnionDeletedClusterInr
                left.incidence right.incidence cluster ↔
          definition57DeletedTargetClusterOfLine right rightWellFormed line =
            cluster
      rw [definition57DeletedTargetClusterOfLine_terminalDisjointUnion_inr
        left right boundsEq leftWellFormed rightWellFormed line]
      exact (RawIncidence.disjointUnionDeletedClusterInr_injective
        left.incidence right.incidence).eq_iff)
    (fun line h =>
      RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence
        (definition57DeletedTargetClusterOfLine left leftWellFormed line)
        cluster (by
          change
            definition57DeletedTargetClusterOfLine
                (MoleculeData.disjointUnionData left right boundsEq)
                (definition57TerminalDisjointUnionWellFormed
                  left right boundsEq leftWellFormed rightWellFormed)
                (RawIncidence.inlLine left.incidence right.incidence line) =
              RawIncidence.disjointUnionDeletedClusterInr
                left.incidence right.incidence cluster at h
          rw [definition57DeletedTargetClusterOfLine_terminalDisjointUnion_inl
            left right boundsEq leftWellFormed rightWellFormed line]
            at h
          exact h))

@[simp] theorem definition57TerminalDisjointUnionClusterLineEquiv_inr_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : right.incidence.DeletedCluster)
    (line : Definition57DeletedTargetClusterLine right rightWellFormed cluster) :
    (definition57TerminalDisjointUnionClusterLineEquiv_inr
      left right boundsEq leftWellFormed rightWellFormed cluster line).1 =
      RawIncidence.inrLine left.incidence right.incidence line.1 :=
  rfl

/-! ## Certified line ends -/

/-- The certified bottom ends of a disjoint union are exactly the coproduct
of the certified bottom ends of its two summands. -/
def definition57TerminalDisjointUnionBottomEndEquiv
    (left right : RawIncidence) :
    left.BottomEnd ⊕ right.BottomEnd ≃
      (RawIncidence.disjointUnion left right).BottomEnd :=
  Equiv.ofBijective
    (fun source => match source with
      | .inl endEdge => RawIncidence.inlBottomEnd left right endEdge
      | .inr endEdge => RawIncidence.inrBottomEnd left right endEdge)
    ⟨by
      intro first second h
      cases first with
      | inl firstEnd =>
          cases second with
          | inl secondEnd =>
              exact congrArg Sum.inl
                ((RawIncidence.inlBottomEnd left right).injective h)
          | inr secondEnd =>
              exact False.elim
                (RawIncidence.inlEdge_ne_inrEdge left right
                  firstEnd.1 secondEnd.1
                  (congrArg (fun endEdge => endEdge.1) h))
      | inr firstEnd =>
          cases second with
          | inl secondEnd =>
              exact False.elim
                (RawIncidence.inlEdge_ne_inrEdge left right
                  secondEnd.1 firstEnd.1
                  (congrArg (fun endEdge => endEdge.1) h).symm)
          | inr secondEnd =>
              exact congrArg Sum.inr
                ((RawIncidence.inrBottomEnd left right).injective h), by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionEdgeEquiv left right).surjective target.1
      cases source with
      | inl sourceEdge =>
          have hBottom : left.IsBottomEnd sourceEdge :=
            (RawIncidence.disjointUnion_isBottomEnd_inl_iff
              left right sourceEdge).1 (by
                change (RawIncidence.disjointUnion left right).IsBottomEnd
                  (RawIncidence.disjointUnionEdgeEquiv left right
                    (.inl sourceEdge))
                rw [hsource]
                exact target.2)
          refine ⟨.inl ⟨sourceEdge, hBottom⟩, ?_⟩
          apply Subtype.ext
          exact hsource
      | inr sourceEdge =>
          have hBottom : right.IsBottomEnd sourceEdge :=
            (RawIncidence.disjointUnion_isBottomEnd_inr_iff
              left right sourceEdge).1 (by
                change (RawIncidence.disjointUnion left right).IsBottomEnd
                  (RawIncidence.disjointUnionEdgeEquiv left right
                    (.inr sourceEdge))
                rw [hsource]
                exact target.2)
          refine ⟨.inr ⟨sourceEdge, hBottom⟩, ?_⟩
          apply Subtype.ext
          exact hsource⟩

@[simp] theorem definition57TerminalDisjointUnionBottomEndEquiv_inl
    (left right : RawIncidence) (endEdge : left.BottomEnd) :
    definition57TerminalDisjointUnionBottomEndEquiv left right (.inl endEdge) =
      RawIncidence.inlBottomEnd left right endEdge :=
  rfl

@[simp] theorem definition57TerminalDisjointUnionBottomEndEquiv_inr
    (left right : RawIncidence) (endEdge : right.BottomEnd) :
    definition57TerminalDisjointUnionBottomEndEquiv left right (.inr endEdge) =
      RawIncidence.inrBottomEnd left right endEdge :=
  rfl

/-- The certified top ends of a disjoint union are exactly the coproduct of
the certified top ends of its two summands. -/
def definition57TerminalDisjointUnionTopEndEquiv
    (left right : RawIncidence) :
    left.TopEnd ⊕ right.TopEnd ≃
      (RawIncidence.disjointUnion left right).TopEnd :=
  Equiv.ofBijective
    (fun source => match source with
      | .inl endEdge => RawIncidence.inlTopEnd left right endEdge
      | .inr endEdge => RawIncidence.inrTopEnd left right endEdge)
    ⟨by
      intro first second h
      cases first with
      | inl firstEnd =>
          cases second with
          | inl secondEnd =>
              exact congrArg Sum.inl
                ((RawIncidence.inlTopEnd left right).injective h)
          | inr secondEnd =>
              exact False.elim
                (RawIncidence.inlEdge_ne_inrEdge left right
                  firstEnd.1 secondEnd.1
                  (congrArg (fun endEdge => endEdge.1) h))
      | inr firstEnd =>
          cases second with
          | inl secondEnd =>
              exact False.elim
                (RawIncidence.inlEdge_ne_inrEdge left right
                  secondEnd.1 firstEnd.1
                  (congrArg (fun endEdge => endEdge.1) h).symm)
          | inr secondEnd =>
              exact congrArg Sum.inr
                ((RawIncidence.inrTopEnd left right).injective h), by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionEdgeEquiv left right).surjective target.1
      cases source with
      | inl sourceEdge =>
          have hTop : left.IsTopEnd sourceEdge :=
            (RawIncidence.disjointUnion_isTopEnd_inl_iff
              left right sourceEdge).1 (by
                change (RawIncidence.disjointUnion left right).IsTopEnd
                  (RawIncidence.disjointUnionEdgeEquiv left right
                    (.inl sourceEdge))
                rw [hsource]
                exact target.2)
          refine ⟨.inl ⟨sourceEdge, hTop⟩, ?_⟩
          apply Subtype.ext
          exact hsource
      | inr sourceEdge =>
          have hTop : right.IsTopEnd sourceEdge :=
            (RawIncidence.disjointUnion_isTopEnd_inr_iff
              left right sourceEdge).1 (by
                change (RawIncidence.disjointUnion left right).IsTopEnd
                  (RawIncidence.disjointUnionEdgeEquiv left right
                    (.inr sourceEdge))
                rw [hsource]
                exact target.2)
          refine ⟨.inr ⟨sourceEdge, hTop⟩, ?_⟩
          apply Subtype.ext
          exact hsource⟩

@[simp] theorem definition57TerminalDisjointUnionTopEndEquiv_inl
    (left right : RawIncidence) (endEdge : left.TopEnd) :
    definition57TerminalDisjointUnionTopEndEquiv left right (.inl endEdge) =
      RawIncidence.inlTopEnd left right endEdge :=
  rfl

@[simp] theorem definition57TerminalDisjointUnionTopEndEquiv_inr
    (left right : RawIncidence) (endEdge : right.TopEnd) :
    definition57TerminalDisjointUnionTopEndEquiv left right (.inr endEdge) =
      RawIncidence.inrTopEnd left right endEdge :=
  rfl

/-- Bottom ends of a left deleted cluster are exactly the bottom ends of its
injected cluster in the canonical terminal union. -/
def definition57TerminalDisjointUnionClusterBottomEndEquiv_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterBottomEnd left cluster ≃
      Definition57DeletedTargetClusterBottomEnd
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster) :=
  leftSubtypeEquivOfSumEquiv
    (definition57TerminalDisjointUnionBottomEndEquiv
      left.incidence right.incidence)
    (fun endEdge => left.incidence.deletedClusterOfEdge endEdge.1 = cluster)
    (fun endEdge =>
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge endEdge.1 =
      RawIncidence.disjointUnionDeletedClusterInl
        left.incidence right.incidence cluster)
    (fun endEdge => by
      rw [definition57TerminalDisjointUnionBottomEndEquiv_inl]
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            (RawIncidence.inlEdge left.incidence right.incidence endEdge.1) =
            RawIncidence.disjointUnionDeletedClusterInl
              left.incidence right.incidence cluster ↔
          left.incidence.deletedClusterOfEdge endEdge.1 = cluster
      rw [← RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge]
      exact (RawIncidence.disjointUnionDeletedClusterInl_injective
        left.incidence right.incidence).eq_iff)
    (fun endEdge h => by
      rw [definition57TerminalDisjointUnionBottomEndEquiv_inr] at h
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            (RawIncidence.inrEdge left.incidence right.incidence endEdge.1) =
          RawIncidence.disjointUnionDeletedClusterInl
            left.incidence right.incidence cluster at h
      rw [← RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge] at h
      exact RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence cluster
        (right.incidence.deletedClusterOfEdge endEdge.1) h.symm)

@[simp] theorem definition57TerminalDisjointUnionClusterBottomEndEquiv_inl_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster)
    (endEdge : Definition57DeletedTargetClusterBottomEnd left cluster) :
    (definition57TerminalDisjointUnionClusterBottomEndEquiv_inl
      left right boundsEq cluster endEdge).1 =
      RawIncidence.inlBottomEnd left.incidence right.incidence endEdge.1 :=
  rfl

/-- Right-cluster bottom-end counterpart. -/
def definition57TerminalDisjointUnionClusterBottomEndEquiv_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterBottomEnd right cluster ≃
      Definition57DeletedTargetClusterBottomEnd
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster) :=
  rightSubtypeEquivOfSumEquiv
    (definition57TerminalDisjointUnionBottomEndEquiv
      left.incidence right.incidence)
    (fun endEdge => right.incidence.deletedClusterOfEdge endEdge.1 = cluster)
    (fun endEdge =>
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge endEdge.1 =
      RawIncidence.disjointUnionDeletedClusterInr
        left.incidence right.incidence cluster)
    (fun endEdge => by
      rw [definition57TerminalDisjointUnionBottomEndEquiv_inr]
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            (RawIncidence.inrEdge left.incidence right.incidence endEdge.1) =
            RawIncidence.disjointUnionDeletedClusterInr
              left.incidence right.incidence cluster ↔
          right.incidence.deletedClusterOfEdge endEdge.1 = cluster
      rw [← RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge]
      exact (RawIncidence.disjointUnionDeletedClusterInr_injective
        left.incidence right.incidence).eq_iff)
    (fun endEdge h => by
      rw [definition57TerminalDisjointUnionBottomEndEquiv_inl] at h
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            (RawIncidence.inlEdge left.incidence right.incidence endEdge.1) =
          RawIncidence.disjointUnionDeletedClusterInr
            left.incidence right.incidence cluster at h
      rw [← RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge] at h
      exact RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence
        (left.incidence.deletedClusterOfEdge endEdge.1) cluster h)

@[simp] theorem definition57TerminalDisjointUnionClusterBottomEndEquiv_inr_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster)
    (endEdge : Definition57DeletedTargetClusterBottomEnd right cluster) :
    (definition57TerminalDisjointUnionClusterBottomEndEquiv_inr
      left right boundsEq cluster endEdge).1 =
      RawIncidence.inrBottomEnd left.incidence right.incidence endEdge.1 :=
  rfl

/-- Top ends of a left deleted cluster are exactly the top ends of its
injected cluster in the canonical terminal union. -/
def definition57TerminalDisjointUnionClusterTopEndEquiv_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterTopEnd left cluster ≃
      Definition57DeletedTargetClusterTopEnd
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster) :=
  leftSubtypeEquivOfSumEquiv
    (definition57TerminalDisjointUnionTopEndEquiv
      left.incidence right.incidence)
    (fun endEdge => left.incidence.deletedClusterOfEdge endEdge.1 = cluster)
    (fun endEdge =>
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge endEdge.1 =
      RawIncidence.disjointUnionDeletedClusterInl
        left.incidence right.incidence cluster)
    (fun endEdge => by
      rw [definition57TerminalDisjointUnionTopEndEquiv_inl]
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            (RawIncidence.inlEdge left.incidence right.incidence endEdge.1) =
            RawIncidence.disjointUnionDeletedClusterInl
              left.incidence right.incidence cluster ↔
          left.incidence.deletedClusterOfEdge endEdge.1 = cluster
      rw [← RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge]
      exact (RawIncidence.disjointUnionDeletedClusterInl_injective
        left.incidence right.incidence).eq_iff)
    (fun endEdge h => by
      rw [definition57TerminalDisjointUnionTopEndEquiv_inr] at h
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            (RawIncidence.inrEdge left.incidence right.incidence endEdge.1) =
          RawIncidence.disjointUnionDeletedClusterInl
            left.incidence right.incidence cluster at h
      rw [← RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge] at h
      exact RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence cluster
        (right.incidence.deletedClusterOfEdge endEdge.1) h.symm)

@[simp] theorem definition57TerminalDisjointUnionClusterTopEndEquiv_inl_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster)
    (endEdge : Definition57DeletedTargetClusterTopEnd left cluster) :
    (definition57TerminalDisjointUnionClusterTopEndEquiv_inl
      left right boundsEq cluster endEdge).1 =
      RawIncidence.inlTopEnd left.incidence right.incidence endEdge.1 :=
  rfl

/-- Right-cluster top-end counterpart. -/
def definition57TerminalDisjointUnionClusterTopEndEquiv_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterTopEnd right cluster ≃
      Definition57DeletedTargetClusterTopEnd
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster) :=
  rightSubtypeEquivOfSumEquiv
    (definition57TerminalDisjointUnionTopEndEquiv
      left.incidence right.incidence)
    (fun endEdge => right.incidence.deletedClusterOfEdge endEdge.1 = cluster)
    (fun endEdge =>
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge endEdge.1 =
      RawIncidence.disjointUnionDeletedClusterInr
        left.incidence right.incidence cluster)
    (fun endEdge => by
      rw [definition57TerminalDisjointUnionTopEndEquiv_inr]
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            (RawIncidence.inrEdge left.incidence right.incidence endEdge.1) =
            RawIncidence.disjointUnionDeletedClusterInr
              left.incidence right.incidence cluster ↔
          right.incidence.deletedClusterOfEdge endEdge.1 = cluster
      rw [← RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge]
      exact (RawIncidence.disjointUnionDeletedClusterInr_injective
        left.incidence right.incidence).eq_iff)
    (fun endEdge h => by
      rw [definition57TerminalDisjointUnionTopEndEquiv_inl] at h
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            (RawIncidence.inlEdge left.incidence right.incidence endEdge.1) =
          RawIncidence.disjointUnionDeletedClusterInr
            left.incidence right.incidence cluster at h
      rw [← RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge] at h
      exact RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence
        (left.incidence.deletedClusterOfEdge endEdge.1) cluster h)

@[simp] theorem definition57TerminalDisjointUnionClusterTopEndEquiv_inr_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster)
    (endEdge : Definition57DeletedTargetClusterTopEnd right cluster) :
    (definition57TerminalDisjointUnionClusterTopEndEquiv_inr
      left right boundsEq cluster endEdge).1 =
      RawIncidence.inrTopEnd left.incidence right.incidence endEdge.1 :=
  rfl

/-! ## Initial links -/

/-- A left initial link is internal to an injected left deleted cluster
exactly when it is internal to the source cluster. -/
theorem definition57LinkBelongsToTerminalDisjointUnionCluster_inl_iff
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster)
    (link : left.incidence.Link) :
    Definition57LinkBelongsToDeletedTargetCluster
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster)
        (RawIncidence.inlLink left.incidence right.incidence link) ↔
      Definition57LinkBelongsToDeletedTargetCluster left cluster link := by
  unfold Definition57LinkBelongsToDeletedTargetCluster
  change
    (∀ endEdge :
        (RawIncidence.disjointUnion left.incidence right.incidence).BottomEnd,
      endEdge ∈ (MoleculeData.disjointUnionLinks left right).linkEnds
          (RawIncidence.inlLink left.incidence right.incidence link) →
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge endEdge.1 =
          RawIncidence.disjointUnionDeletedClusterInl
            left.incidence right.incidence cluster) ↔
      ∀ endEdge : left.incidence.BottomEnd,
        endEdge ∈ left.links.linkEnds link →
          left.incidence.deletedClusterOfEdge endEdge.1 = cluster
  constructor
  · intro htarget sourceEnd hsourceMem
    have hunionMem :
        RawIncidence.inlBottomEnd left.incidence right.incidence sourceEnd ∈
          (MoleculeData.disjointUnionLinks left right).linkEnds
            (RawIncidence.inlLink left.incidence right.incidence link) := by
      rw [MoleculeData.disjointUnionLinks_linkEnds_inl, Sym2.mem_map]
      exact ⟨sourceEnd, hsourceMem, rfl⟩
    have hcluster := htarget
      (RawIncidence.inlBottomEnd left.incidence right.incidence sourceEnd)
      hunionMem
    change
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge
          (RawIncidence.inlEdge left.incidence right.incidence sourceEnd.1) =
        RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster at hcluster
    apply (RawIncidence.disjointUnionDeletedClusterInl_injective
      left.incidence right.incidence)
    rw [RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge]
    exact hcluster
  · intro hsource unionEnd hunionMem
    change unionEnd ∈
        (MoleculeData.disjointUnionLinks left right).linkEnds
          (RawIncidence.inlLink left.incidence right.incidence link) at hunionMem
    rw [MoleculeData.disjointUnionLinks_linkEnds_inl, Sym2.mem_map] at hunionMem
    rcases hunionMem with ⟨sourceEnd, hsourceMem, rfl⟩
    have hcluster := hsource sourceEnd hsourceMem
    change
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge
          (RawIncidence.inlEdge left.incidence right.incidence sourceEnd.1) =
        RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster
    rw [← RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge,
      hcluster]

/-- A right initial link cannot be internal to a left injected deleted
cluster. -/
theorem definition57LinkBelongsToTerminalDisjointUnionCluster_inr_not_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster)
    (link : right.incidence.Link) :
    ¬ Definition57LinkBelongsToDeletedTargetCluster
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster)
        (RawIncidence.inrLink left.incidence right.incidence link) := by
  unfold Definition57LinkBelongsToDeletedTargetCluster
  change ¬ ∀ endEdge :
      (RawIncidence.disjointUnion left.incidence right.incidence).BottomEnd,
    endEdge ∈ (MoleculeData.disjointUnionLinks left right).linkEnds
        (RawIncidence.inrLink left.incidence right.incidence link) →
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge endEdge.1 =
        RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster
  intro htarget
  induction hends : right.links.linkEnds link using Sym2.inductionOn with
  | _ first second =>
      have hunionMem :
          RawIncidence.inrBottomEnd left.incidence right.incidence first ∈
            (MoleculeData.disjointUnionLinks left right).linkEnds
              (RawIncidence.inrLink left.incidence right.incidence link) := by
        rw [MoleculeData.disjointUnionLinks_linkEnds_inr, hends, Sym2.mem_map]
        exact ⟨first, by simp, rfl⟩
      have hcluster := htarget
        (RawIncidence.inrBottomEnd left.incidence right.incidence first)
        hunionMem
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            (RawIncidence.inrEdge left.incidence right.incidence first.1) =
          RawIncidence.disjointUnionDeletedClusterInl
            left.incidence right.incidence cluster at hcluster
      rw [← RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge]
        at hcluster
      exact RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence cluster
        (right.incidence.deletedClusterOfEdge first.1) hcluster.symm

/-- A right initial link is internal to an injected right deleted cluster
exactly when it is internal to the source cluster. -/
theorem definition57LinkBelongsToTerminalDisjointUnionCluster_inr_iff
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster)
    (link : right.incidence.Link) :
    Definition57LinkBelongsToDeletedTargetCluster
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster)
        (RawIncidence.inrLink left.incidence right.incidence link) ↔
      Definition57LinkBelongsToDeletedTargetCluster right cluster link := by
  unfold Definition57LinkBelongsToDeletedTargetCluster
  change
    (∀ endEdge :
        (RawIncidence.disjointUnion left.incidence right.incidence).BottomEnd,
      endEdge ∈ (MoleculeData.disjointUnionLinks left right).linkEnds
          (RawIncidence.inrLink left.incidence right.incidence link) →
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge endEdge.1 =
          RawIncidence.disjointUnionDeletedClusterInr
            left.incidence right.incidence cluster) ↔
      ∀ endEdge : right.incidence.BottomEnd,
        endEdge ∈ right.links.linkEnds link →
          right.incidence.deletedClusterOfEdge endEdge.1 = cluster
  constructor
  · intro htarget sourceEnd hsourceMem
    have hunionMem :
        RawIncidence.inrBottomEnd left.incidence right.incidence sourceEnd ∈
          (MoleculeData.disjointUnionLinks left right).linkEnds
            (RawIncidence.inrLink left.incidence right.incidence link) := by
      rw [MoleculeData.disjointUnionLinks_linkEnds_inr, Sym2.mem_map]
      exact ⟨sourceEnd, hsourceMem, rfl⟩
    have hcluster := htarget
      (RawIncidence.inrBottomEnd left.incidence right.incidence sourceEnd)
      hunionMem
    change
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge
          (RawIncidence.inrEdge left.incidence right.incidence sourceEnd.1) =
        RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster at hcluster
    apply (RawIncidence.disjointUnionDeletedClusterInr_injective
      left.incidence right.incidence)
    rw [RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge]
    exact hcluster
  · intro hsource unionEnd hunionMem
    change unionEnd ∈
        (MoleculeData.disjointUnionLinks left right).linkEnds
          (RawIncidence.inrLink left.incidence right.incidence link) at hunionMem
    rw [MoleculeData.disjointUnionLinks_linkEnds_inr, Sym2.mem_map] at hunionMem
    rcases hunionMem with ⟨sourceEnd, hsourceMem, rfl⟩
    have hcluster := hsource sourceEnd hsourceMem
    change
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge
          (RawIncidence.inrEdge left.incidence right.incidence sourceEnd.1) =
        RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster
    rw [← RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge,
      hcluster]

/-- A left initial link cannot be internal to a right injected deleted
cluster. -/
theorem definition57LinkBelongsToTerminalDisjointUnionCluster_inl_not_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster)
    (link : left.incidence.Link) :
    ¬ Definition57LinkBelongsToDeletedTargetCluster
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster)
        (RawIncidence.inlLink left.incidence right.incidence link) := by
  unfold Definition57LinkBelongsToDeletedTargetCluster
  change ¬ ∀ endEdge :
      (RawIncidence.disjointUnion left.incidence right.incidence).BottomEnd,
    endEdge ∈ (MoleculeData.disjointUnionLinks left right).linkEnds
        (RawIncidence.inlLink left.incidence right.incidence link) →
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge endEdge.1 =
        RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster
  intro htarget
  induction hends : left.links.linkEnds link using Sym2.inductionOn with
  | _ first second =>
      have hunionMem :
          RawIncidence.inlBottomEnd left.incidence right.incidence first ∈
            (MoleculeData.disjointUnionLinks left right).linkEnds
              (RawIncidence.inlLink left.incidence right.incidence link) := by
        rw [MoleculeData.disjointUnionLinks_linkEnds_inl, hends, Sym2.mem_map]
        exact ⟨first, by simp, rfl⟩
      have hcluster := htarget
        (RawIncidence.inlBottomEnd left.incidence right.incidence first)
        hunionMem
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            (RawIncidence.inlEdge left.incidence right.incidence first.1) =
          RawIncidence.disjointUnionDeletedClusterInr
            left.incidence right.incidence cluster at hcluster
      rw [← RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge]
        at hcluster
      exact RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence
        (left.incidence.deletedClusterOfEdge first.1) cluster hcluster

/-- Initial links of a left deleted cluster are exactly the initial links of
its injected cluster in the canonical terminal union. -/
def definition57TerminalDisjointUnionClusterLinkEquiv_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterLink left cluster ≃
      Definition57DeletedTargetClusterLink
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster) :=
  leftSubtypeEquivOfSumEquiv
    (RawIncidence.disjointUnionLinkEquiv left.incidence right.incidence)
    (Definition57LinkBelongsToDeletedTargetCluster left cluster)
    (Definition57LinkBelongsToDeletedTargetCluster
      (MoleculeData.disjointUnionData left right boundsEq)
      (RawIncidence.disjointUnionDeletedClusterInl
        left.incidence right.incidence cluster))
    (definition57LinkBelongsToTerminalDisjointUnionCluster_inl_iff
      left right boundsEq cluster)
    (definition57LinkBelongsToTerminalDisjointUnionCluster_inr_not_inl
      left right boundsEq cluster)

@[simp] theorem definition57TerminalDisjointUnionClusterLinkEquiv_inl_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster)
    (link : Definition57DeletedTargetClusterLink left cluster) :
    (definition57TerminalDisjointUnionClusterLinkEquiv_inl
      left right boundsEq cluster link).1 =
      RawIncidence.inlLink left.incidence right.incidence link.1 :=
  rfl

/-- Right-cluster initial-link counterpart. -/
def definition57TerminalDisjointUnionClusterLinkEquiv_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterLink right cluster ≃
      Definition57DeletedTargetClusterLink
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster) :=
  rightSubtypeEquivOfSumEquiv
    (RawIncidence.disjointUnionLinkEquiv left.incidence right.incidence)
    (Definition57LinkBelongsToDeletedTargetCluster right cluster)
    (Definition57LinkBelongsToDeletedTargetCluster
      (MoleculeData.disjointUnionData left right boundsEq)
      (RawIncidence.disjointUnionDeletedClusterInr
        left.incidence right.incidence cluster))
    (definition57LinkBelongsToTerminalDisjointUnionCluster_inr_iff
      left right boundsEq cluster)
    (definition57LinkBelongsToTerminalDisjointUnionCluster_inl_not_inr
      left right boundsEq cluster)

@[simp] theorem definition57TerminalDisjointUnionClusterLinkEquiv_inr_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster)
    (link : Definition57DeletedTargetClusterLink right cluster) :
    (definition57TerminalDisjointUnionClusterLinkEquiv_inr
      left right boundsEq cluster link).1 =
      RawIncidence.inrLink left.incidence right.incidence link.1 :=
  rfl

/-! ## Seven-carrier packages and the actual recursive target -/

@[simp] theorem definition57TerminalDisjointUnionClusterEdgeEquiv_inl_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster)
    (edge : Definition57DeletedTargetClusterEdge left cluster) :
    (definition57TerminalDisjointUnionClusterEdgeEquiv_inl
      left right boundsEq cluster edge).1 =
      RawIncidence.inlEdge left.incidence right.incidence edge.1 :=
  rfl

@[simp] theorem definition57TerminalDisjointUnionClusterEdgeEquiv_inr_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster)
    (edge : Definition57DeletedTargetClusterEdge right cluster) :
    (definition57TerminalDisjointUnionClusterEdgeEquiv_inr
      left right boundsEq cluster edge).1 =
      RawIncidence.inrEdge left.incidence right.incidence edge.1 :=
  rfl

@[simp] theorem definition57TerminalDisjointUnionClusterPortEquiv_inl_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster)
    (port : Definition57DeletedTargetClusterPort left cluster) :
    (definition57TerminalDisjointUnionClusterPortEquiv_inl
      left right boundsEq cluster port).1 =
      RawIncidence.inlPort left.incidence right.incidence port.1 :=
  rfl

@[simp] theorem definition57TerminalDisjointUnionClusterPortEquiv_inr_val
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster)
    (port : Definition57DeletedTargetClusterPort right cluster) :
    (definition57TerminalDisjointUnionClusterPortEquiv_inr
      left right boundsEq cluster port).1 =
      RawIncidence.inrPort left.incidence right.incidence port.1 :=
  rfl

/-- Carrier-exact identification of all seven stored carriers of one deleted
cluster.  This package intentionally contains no ambient map: primitive-law
coherence is a separate obligation whenever the equivalences do not arise by
restricting a `MoleculeDataIso`. -/
structure Definition57DeletedClusterSevenCarrierEquiv
    (source target : MoleculeData)
    (sourceWellFormed : source.WellFormed)
    (targetWellFormed : target.WellFormed)
    (sourceCluster : source.incidence.DeletedCluster)
    (targetCluster : target.incidence.DeletedCluster) where
  atomEquiv : Definition57DeletedTargetClusterAtom source sourceCluster ≃
    Definition57DeletedTargetClusterAtom target targetCluster
  edgeEquiv : Definition57DeletedTargetClusterEdge source sourceCluster ≃
    Definition57DeletedTargetClusterEdge target targetCluster
  portEquiv : Definition57DeletedTargetClusterPort source sourceCluster ≃
    Definition57DeletedTargetClusterPort target targetCluster
  lineEquiv :
    Definition57DeletedTargetClusterLine source sourceWellFormed
        sourceCluster ≃
      Definition57DeletedTargetClusterLine target targetWellFormed
        targetCluster
  bottomEndEquiv :
    Definition57DeletedTargetClusterBottomEnd source sourceCluster ≃
      Definition57DeletedTargetClusterBottomEnd target targetCluster
  topEndEquiv :
    Definition57DeletedTargetClusterTopEnd source sourceCluster ≃
      Definition57DeletedTargetClusterTopEnd target targetCluster
  linkEquiv : Definition57DeletedTargetClusterLink source sourceCluster ≃
    Definition57DeletedTargetClusterLink target targetCluster

/-- Composition of two exact seven-carrier packages. -/
def Definition57DeletedClusterSevenCarrierEquiv.trans
    {source middle target : MoleculeData}
    {sourceWellFormed : source.WellFormed}
    {middleWellFormed : middle.WellFormed}
    {targetWellFormed : target.WellFormed}
    {sourceCluster : source.incidence.DeletedCluster}
    {middleCluster : middle.incidence.DeletedCluster}
    {targetCluster : target.incidence.DeletedCluster}
    (first : Definition57DeletedClusterSevenCarrierEquiv source middle
      sourceWellFormed middleWellFormed sourceCluster middleCluster)
    (second : Definition57DeletedClusterSevenCarrierEquiv middle target
      middleWellFormed targetWellFormed middleCluster targetCluster) :
    Definition57DeletedClusterSevenCarrierEquiv source target
      sourceWellFormed targetWellFormed sourceCluster targetCluster where
  atomEquiv := first.atomEquiv.trans second.atomEquiv
  edgeEquiv := first.edgeEquiv.trans second.edgeEquiv
  portEquiv := first.portEquiv.trans second.portEquiv
  lineEquiv := first.lineEquiv.trans second.lineEquiv
  bottomEndEquiv := first.bottomEndEquiv.trans second.bottomEndEquiv
  topEndEquiv := first.topEndEquiv.trans second.topEndEquiv
  linkEquiv := first.linkEquiv.trans second.linkEquiv

/-- Forget the primitive-law fields of an ambient-isomorphism carrier
package while retaining all seven exact carrier equivalences. -/
def Definition57DeletedClusterSevenCarrierEquiv.ofCarrierIso
    {source target : MoleculeData} {iso : MoleculeDataIso source target}
    {sourceWellFormed : source.WellFormed}
    {targetWellFormed : target.WellFormed}
    {sourceCluster : source.incidence.DeletedCluster}
    {targetCluster : target.incidence.DeletedCluster}
    (carrierIso : Definition57TerminalReconstruction.DeletedClusterCarrierIso
      source target iso sourceWellFormed targetWellFormed
      sourceCluster targetCluster) :
    Definition57DeletedClusterSevenCarrierEquiv source target
      sourceWellFormed targetWellFormed sourceCluster targetCluster where
  atomEquiv := carrierIso.atomEquiv
  edgeEquiv := carrierIso.edgeEquiv
  portEquiv := carrierIso.portEquiv
  lineEquiv := carrierIso.lineEquiv
  bottomEndEquiv := carrierIso.bottomEndEquiv
  topEndEquiv := carrierIso.topEndEquiv
  linkEquiv := carrierIso.linkEquiv

/-- All seven carriers of a left summand cluster inside the canonical
terminal disjoint union. -/
def definition57TerminalDisjointUnionClusterSevenCarrierEquiv_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedClusterSevenCarrierEquiv left
      (MoleculeData.disjointUnionData left right boundsEq)
      leftWellFormed
      (definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed)
      cluster
      (RawIncidence.disjointUnionDeletedClusterInl
        left.incidence right.incidence cluster) where
  atomEquiv := definition57TerminalDisjointUnionClusterAtomEquiv_inl
    left right boundsEq cluster
  edgeEquiv := definition57TerminalDisjointUnionClusterEdgeEquiv_inl
    left right boundsEq cluster
  portEquiv := definition57TerminalDisjointUnionClusterPortEquiv_inl
    left right boundsEq cluster
  lineEquiv := definition57TerminalDisjointUnionClusterLineEquiv_inl
    left right boundsEq leftWellFormed rightWellFormed cluster
  bottomEndEquiv :=
    definition57TerminalDisjointUnionClusterBottomEndEquiv_inl
      left right boundsEq cluster
  topEndEquiv := definition57TerminalDisjointUnionClusterTopEndEquiv_inl
    left right boundsEq cluster
  linkEquiv := definition57TerminalDisjointUnionClusterLinkEquiv_inl
    left right boundsEq cluster

/-- Right-summand seven-carrier counterpart. -/
def definition57TerminalDisjointUnionClusterSevenCarrierEquiv_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (leftWellFormed : left.WellFormed)
    (rightWellFormed : right.WellFormed)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedClusterSevenCarrierEquiv right
      (MoleculeData.disjointUnionData left right boundsEq)
      rightWellFormed
      (definition57TerminalDisjointUnionWellFormed left right boundsEq
        leftWellFormed rightWellFormed)
      cluster
      (RawIncidence.disjointUnionDeletedClusterInr
        left.incidence right.incidence cluster) where
  atomEquiv := definition57TerminalDisjointUnionClusterAtomEquiv_inr
    left right boundsEq cluster
  edgeEquiv := definition57TerminalDisjointUnionClusterEdgeEquiv_inr
    left right boundsEq cluster
  portEquiv := definition57TerminalDisjointUnionClusterPortEquiv_inr
    left right boundsEq cluster
  lineEquiv := definition57TerminalDisjointUnionClusterLineEquiv_inr
    left right boundsEq leftWellFormed rightWellFormed cluster
  bottomEndEquiv :=
    definition57TerminalDisjointUnionClusterBottomEndEquiv_inr
      left right boundsEq cluster
  topEndEquiv := definition57TerminalDisjointUnionClusterTopEndEquiv_inr
    left right boundsEq cluster
  linkEquiv := definition57TerminalDisjointUnionClusterLinkEquiv_inr
    left right boundsEq cluster

/-- Compose the left terminal summand package with the unconditional terminal
presentation isomorphism to reach the actual target selected by the recursive
disjoint-union deletion. -/
def definition57LeftTerminalClusterToRecursiveTargetSevenCarrierEquiv
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (boundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (cluster : leftTarget.incidence.DeletedCluster) :
    Definition57DeletedClusterSevenCarrierEquiv leftTarget
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
        boundsEq).target
      leftDeletion.target_wellFormed
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
        boundsEq).deletion.target_wellFormed
      cluster
      ((AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
        rightDeletion boundsEq).incidenceIso.deletedClusterEquiv
          (RawIncidence.disjointUnionDeletedClusterInl
            leftTarget.incidence rightTarget.incidence cluster)) :=
  (definition57TerminalDisjointUnionClusterSevenCarrierEquiv_inl
    leftTarget rightTarget
    (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion boundsEq)
    leftDeletion.target_wellFormed rightDeletion.target_wellFormed cluster).trans
      (Definition57DeletedClusterSevenCarrierEquiv.ofCarrierIso
        (definition57DisjointUnionTerminalClusterCarrierIso
          leftDeletion rightDeletion boundsEq
          (RawIncidence.disjointUnionDeletedClusterInl
            leftTarget.incidence rightTarget.incidence cluster)))

/-- Right-terminal counterpart reaching the actual recursively selected
target. -/
def definition57RightTerminalClusterToRecursiveTargetSevenCarrierEquiv
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (boundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (cluster : rightTarget.incidence.DeletedCluster) :
    Definition57DeletedClusterSevenCarrierEquiv rightTarget
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
        boundsEq).target
      rightDeletion.target_wellFormed
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
        boundsEq).deletion.target_wellFormed
      cluster
      ((AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
        rightDeletion boundsEq).incidenceIso.deletedClusterEquiv
          (RawIncidence.disjointUnionDeletedClusterInr
            leftTarget.incidence rightTarget.incidence cluster)) :=
  (definition57TerminalDisjointUnionClusterSevenCarrierEquiv_inr
    leftTarget rightTarget
    (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion boundsEq)
    leftDeletion.target_wellFormed rightDeletion.target_wellFormed cluster).trans
      (Definition57DeletedClusterSevenCarrierEquiv.ofCarrierIso
        (definition57DisjointUnionTerminalClusterCarrierIso
          leftDeletion rightDeletion boundsEq
          (RawIncidence.disjointUnionDeletedClusterInr
            leftTarget.incidence rightTarget.incidence cluster)))

end

end Boltzmann.HardSphere
