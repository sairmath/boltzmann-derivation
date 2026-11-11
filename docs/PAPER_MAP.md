# Paper source-node and dependency map

> **Historical record.** This file belongs to the development record and is no longer
> updated; it describes intermediate states of the work. Theorem 1 was proved on
> 2026-10-06. See the [documentation map](README.md) for the current documents.

Status: M0 source-reviewed draft

## 1. Source lock and conventions

| Field | Value |
|---|---|
| Source | arXiv:2408.07818v3 |
| Title | Long Time Derivation of the Boltzmann Equation from Hard Sphere Dynamics |
| Authors | Yu Deng, Zaher Hani, Xiao Ma |
| Source file | Boltzmann/paper/2408.07818v3.pdf |
| Source length | 192 pages |
| PDF SHA-256 | 61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed |
| Page convention | Printed page number in the paper |
| Page field | First printed page of the declaration unless a range is shown |
| Equation convention | Local equations introduced by the declaration or its proof |

The inventory contains every numbered Definition, Lemma, Proposition, Theorem,
and Corollary in the in-scope source. Remarks are not counted as declaration
nodes. Selected remarks and unnumbered proof blocks that carry formal content
are recorded separately below.

## 2. Inventory counts

| Kind | Count |
|---|---:|
| Definitions | 72 |
| Lemmas | 13 |
| Propositions | 56 |
| Theorems | 1 |
| Numbered corollaries | 0 |
| Total numbered nodes | 142 |

Tier codes:

| Code | Meaning |
|---|---|
| TGT | Frozen final target |
| LB | Load-bearing for the exact proof of Theorem 1 |
| SUP | In-scope supporting or staged validation node |
| EXT | Paper-facing node with an explicit external-result boundary |
| DOC | Documentation-only material excluded from theorem closure |
| BG | Background material excluded from the formal proof API |

In the equations column, S means statement equations, P means proof equations,
C means construction equations preceding the named declaration, and D means
equations in the definition itself. A dash means that the declaration has no
locally numbered equation.

## 3. Numbered source nodes

### 3.1 Section 1 - setup and final theorem

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| D-1.1 | Definition | 1.1.1 | 3 | 1.1-1.5 | LB | Original hard-sphere dynamics, non-overlap domain, collision map, flow, and transport operator. |
| P-1.2 | Proposition | 1.1.1 | 4 | - | EXT | A.e. existence and uniqueness, no simultaneous collisions, finite collision count, and measure-preserving semigroup. Depends on D-1.1 and EXT-ALEXANDER. |
| D-1.3 | Definition | 1.1.2 | 5 | 1.6-1.12 | LB | Grand canonical law, partition function, evolved densities, correlations, and Boltzmann-Grad scaling. Depends on D-1.1 and P-1.2. |
| D-1.4 | Definition | 1.1.3 | 6 | 1.13-1.14 | LB | Hard-sphere Boltzmann equation and collision operator. Depends on collision geometry from D-1.1. |
| T-1 | Theorem | 1.1.4 | 6 | 1.16-1.18 | TGT | Exact final L1 convergence target. Depends on D-1.1, D-1.3, D-1.4, and E-1.15. |
| D-1.6 | Definition | 1.5 | 13 | 1.30-1.34 | LB | Layering, constants, parameter hierarchy, notation, and explicit theta. Depends on T-1, P-A.1, and E-1.29. |

### 3.2 Section 3 - molecules and the master cumulant formula

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| D-3.1 | Definition | 3.1 | 25 | - | LB | Layered molecule incidence structure: atoms, edges, bonds, ends, particle lines, layers, and links.  The lifespan endpoints of every raw particle line are read with the nonempty-occurrence semantics made explicit by P-10.4(5); Appendix B, Table 3 corroborates the first/last-occurrence reading. Depends on D-1.6. |
| D-3.2 | Definition | 3.1 | 26 | - | LB | Full molecule, meaning no fixed ends. Depends on D-3.1. |
| D-3.3 | Definition | 3.1 | 26 | - | LB | Labels and root particle lines. Depends on D-3.1. |
| D-3.5 | Definition | 3.1 | 27 | - | LB | Parent and descendant ordering of atoms. Depends on D-3.1. |
| D-3.6 | Definition | 3.1 | 27 | - | LB | Standard atom, edge, end, particle-line, and cardinality sets. Depends on D-3.1. |
| D-3.7 | Definition | 3.2 | 27 | - | LB | Admissible particle trajectories. Depends on D-1.1 and D-1.6. |
| D-3.8 | Definition | 3.2 | 28 | - | LB | Topological reduction from an admissible trajectory to a molecule. Depends on D-3.1 and D-3.7. |
| D-3.10 | Definition | 3.3 | 28 | - | LB | Create or delete an O-atom. Depends on D-3.1. |
| D-3.11 | Definition | 3.3 | 29 | - | LB | Clusters and cluster graph after deleting O-atoms. Depends on D-3.10. |
| D-3.12 | Definition | 3.3 | 29 | - | LB | C-molecule. Depends on D-3.1. |
| D-3.13 | Definition | 3.3 | 29 | unnumbered rho formula | LB | Recollision number and circuit rank. Depends on D-3.1 and finite graph theory. |
| D-3.15 | Definition | 3.4 | 29 | 3.3-3.4 | LB | Generic history-dependent modified dynamics and preimage-sum transport. Depends on D-3.7. |
| D-3.17 | Definition | 3.4 | 30 | - | LB | Molecule-prescribed dynamics. Depends on D-3.8, D-3.12, and D-3.15. |
| D-3.18 | Definition | 3.5 | 31 | 3.5-3.6 | LB | Layer particle-line sets and root sets. Depends on D-3.1 and D-3.3. |
| D-3.19 | Definition | 3.5 | 31 | - | LB | Intersection and connectivity of particle lines through atom sets. Depends on D-3.1. |
| D-3.20 | Definition | 3.5 | 31 | 3.7 | LB | Concrete molecule classes F-Lambda, F-Lambda-err, T-Lambda, T-Lambda-err, and F-Lambda-trc-err. Depends on D-1.6, D-3.11, D-3.13, D-3.18, and D-3.19. |
| D-3.22 | Definition | 3.5 | 32 | 3.8-3.10 | LB | Molecule indicators, initial-link factor, and associated transport operators. Depends on D-3.8, D-3.15, and D-3.17. |
| D-3.23 | Definition | 3.5 | 33 | 3.11-3.13 | LB | Signed and absolute physical molecule integrals. Depends on D-3.22 and D-1.6. |
| P-3.25 | Proposition | 3.5 | 33-34 | S: 3.14-3.20 | LB | Master truncation and cumulant decomposition. Depends on D-1.3, D-3.20, D-3.23, D-4.8, P-5.10, P-5.12, P-5.16, P-5.18, and U-5.6. |

### 3.3 Section 4 - extended and truncated dynamics

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| D-4.1 | Definition | 4.1 | 35 | - | LB | Extended E-dynamics as a special modified dynamics. Depends on D-3.15. |
| D-4.3 | Definition | 4.1 | 35 | 4.2 | LB | Lambda-Gamma truncated T-dynamics. Depends on D-3.8, D-3.13, and D-3.15. |
| P-4.5 | Proposition | 4.1 | 35 | S: 4.3-4.4 | EXT | A.e. well-definedness, E/O agreement, E semigroup, L1 preservation, cluster bounds, and finite collisions. Depends on D-4.1, D-4.3, P-1.2, APP-A-P4.5, EXT-ALEXANDER, and EXT-BFK. |
| D-4.6 | Definition | 4.2 | 35-36 | 4.5-4.6 | LB | Truncated and error domains. Depends on D-4.1, D-3.8, D-3.11, and D-3.13. |
| P-4.7 | Proposition | 4.2 | 36 | S: 4.7; P: 4.8 | LB | Equality of E/T dynamics and operators on the truncated domain. Depends on D-4.3, D-4.6, and P-4.5. |
| D-4.8 | Definition | 4.3 | 37 | C: 4.9-4.16; D: 4.17-4.18 | LB | Truncated and error correlation functions obtained from the layer telescope. Depends on D-1.3, D-1.6, P-4.5, and P-4.7. |

### 3.4 Section 5 - proof of Proposition 3.25

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| D-5.1 | Definition | 5.1 | 37 | 5.1 | LB | Partial dynamics on selected particle sets. Depends on D-4.3 and D-3.17. |
| D-5.3 | Definition | 5.1 | 38 | - | LB | Interaction and noninteraction predicates for partial dynamics and molecule edges. Depends on D-5.1 and D-3.8. |
| L-5.5 | Lemma | 5.1 | 38 | 5.2-5.6 | LB | Decomposition of truncated dynamics into cluster molecules. Depends on D-5.1, D-5.3, and D-4.3. |
| L-5.6 | Lemma | 5.1 | 39 | S: 5.7; P: 5.8-5.9 | LB | Componentwise topological reduction and flow/operator factorization. Depends on D-3.8, D-5.1, and D-5.3. |
| D-5.7 | Definition | 5.2 | 41 | 5.10-5.15 | LB | Extended molecule indicators, Penrose operators, and one-layer molecule classes. Depends on D-5.3 and D-3.20. |
| L-5.9 | Lemma | 5.2 | 42 | 5.16 | LB | The truncated molecule indicator is bounded by the physical molecule indicator. Depends on D-5.7 and D-4.3. |
| P-5.10 | Proposition | 5.2 | 42-48 | S: 5.17; P: 5.18-5.31 | LB | Penrose cancellation and decomposition of the truncated transport operator. Depends on L-5.5, L-5.6, D-5.7, and L-5.9. |
| D-5.11 | Definition | 5.3 | 48 | - | LB | One-layer equivalence-class sets F-Lambda-l and F-Lambda-l-err. Depends on D-5.7. |
| P-5.12 | Proposition | 5.3 | 48 | S: 5.32-5.33; P: 5.34-5.39 | LB | Recurrence formula for the truncated correlation. Depends on D-4.8, P-5.10, and D-5.11. |
| D-5.14 | Definition | 5.4 | 49 | - | LB | Root-connectivity relation from r(M) to H. Depends on D-3.19. |
| P-5.16 | Proposition | 5.4 | 49-54 | S: 5.40-5.46; P: 5.47-5.69 | LB | Layer-to-layer cumulant induction and error recurrence, with the stated convention `E_empty = 1` at the discrete layer times. Depends on P-5.12, D-5.14, and D-3.23. |
| P-5.18 | Proposition | 5.5 | 54-56 | S: 5.70-5.73; P: 5.74-5.82 | LB | Initial hard-core cumulant and forest expansion. Depends on D-1.3, D-3.22, and finite Penrose identities. |

### 3.5 Section 6 - the three principal estimates

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| P-6.1 | Proposition | 6 | 61 | 6.1-6.2 | LB | The approximation fA = f + remainder with weighted Boltzmann-norm error. Depends on P-3.25, P-7.5, P-9.8, P-9.9, P-10.4, P-12.2, P-14.2, P-14.3, P-14.4, P-14.5, P-A.1, and U-14-P6.1. |
| P-6.2 | Proposition | 6 | 61 | 6.3-6.4 | LB | L1 bounds for cumulants E-H and Err1, conditional on earlier-layer P-6.1 estimates. Depends on P-3.25, P-7.2, P-7.5, P-8.18, P-9.1, P-9.2, P-9.3, P-9.7, P-9.8, P-9.9, and U-9.2. |
| P-6.3 | Proposition | 6 | 61 | 6.5 | LB | Final truncation-error L1 estimate. Depends on P-3.25, P-6.1, P-6.2, P-7.2, P-9.7, P-12.2, P-15.1, and U-15-P6.3. |

### 3.6 Section 7 - molecule counting and rigorous local integrals

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| D-7.1 | Definition | 7.1 | 62 | 7.1 | LB | Total complexity parameter rho across layers and initial links. Depends on D-3.13, D-3.18, and P-5.18. |
| P-7.2 | Proposition | 7.1 | 63 | 7.2 | LB | Count of unlabeled molecules at fixed size and complexity. Depends on D-7.1, D-3.20, and P-5.18. |
| D-7.3 | Definition | 7.2 | 64 | 7.3-7.6 | LB | Local molecule operator I-M, collision and overlap factors, and the time-order domain. Depends on D-3.1, D-3.6, and collision geometry. |
| P-7.5 | Proposition | 7.2 | 65-67 | S: 7.7-7.8; P: 7.9-7.16 | LB | Exact equality between the physical L1 molecule integral and I-M(Q-M). Depends on D-3.23, D-7.3, and D-3.8. |

### 3.7 Section 8 - molecule operations

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| D-8.1 | Definition | 8.1 | 67 | - | LB | Deleting, degree, submolecule, and related notions. Depends on D-3.1 and D-3.10. |
| D-8.2 | Definition | 8.1 | 68 | - | LB | Regular molecule. Depends on D-8.1. |
| D-8.3 | Definition | 8.1 | 68 | - | LB | Cutting a regular molecule as free or fixed. Depends on D-8.2. |
| D-8.4 | Definition | 8.1 | 69 | - | LB | Ov-adjacency, ov-connectivity, ov-components, and ov-distance. Depends on D-3.1. |
| L-8.5 | Lemma | 8.1 | 69 | - | LB | Regularity preserved by deletion and cutting. Depends on D-8.1, D-8.2, and D-8.3. |
| D-8.9 | Definition | 8.1 | 70 | - | LB | Splitting by a finite partition of the support of Q. Depends on D-7.3. |
| D-8.10 | Definition | 8.1 | 70 | - | LB | Operation sequences and subcases. Depends on D-8.1, D-8.3, and D-8.9. |
| D-8.11 | Definition | 8.2 | 71 | - | LB | Elementary molecule types 2, 3, 4, 33A, 33B, and 44. Depends on D-8.1, D-8.2, D-8.3, and D-8.4. |
| D-8.12 | Definition | 8.2 | 71 | - | LB | Variable correspondence under deletion and cutting. Depends on D-8.3 and D-7.3. |
| P-8.13 | Proposition | 8.2 | 72 | 8.1 | LB | Delete-O domination for local molecule integrals. Depends on D-8.1 and D-7.3. |
| P-8.14 | Proposition | 8.2 | 72-74 | S: 8.2; P: 8.3-8.6 | LB | Cutting factorization of molecule integrals. Depends on D-8.3, D-8.12, and D-7.3. |
| D-8.16 | Definition | 8.2 | 74 | 8.7 | LB | Ordering of components and composition order after cutting. Depends on D-8.3. |
| P-8.18 | Proposition | 8.2 | 74 | 8.8-8.9 | LB | Integral domination after an arbitrary operation sequence. Depends on P-8.13, P-8.14, D-8.9, D-8.10, and D-8.16. |

### 3.8 Section 9 - local estimates and the master gain theorem

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| P-9.1 | Proposition | 9.1 | 75-77 | S: 9.1-9.9; P: 9.10-9.13 | LB | Exact and rough one-atom integral estimates. Depends on D-7.3 and D-8.11. |
| P-9.2 | Proposition | 9.1 | 77-78 | S: 9.14-9.20; P: 9.21 | LB | One-atom power gains from time, velocity, and position restrictions. Depends on P-9.1 and D-1.6. |
| P-9.3 | Proposition | 9.1 | 78-83 | S: 9.22-9.25; P: 9.26-9.45 | LB | Two-atom 33A, 33B, and 44 gain estimates. Depends on P-9.1 and D-8.11. |
| D-9.4 | Definition | 9.1 | 83 | 9.46-9.50 | LB | Good, normal, and bad elementary molecules. Depends on D-8.11, P-9.2, P-9.3, and D-8.16. |
| P-9.7 | Proposition | 9.1 | 84-85 | 9.51 | LB | Main operation-sequence gain and loss theorem. Depends on D-3.20, D-7.1, D-8.10, D-9.4, P-10.1, P-10.4, P-12.3, P-12.5, P-12.11, P-12.17, P-12.18, P-13.2, P-13.3, P-13.7, P-13.11, P-13.13, and U-13.5. |
| P-9.8 | Proposition | 9.3 | 90-94 | S: 9.83-9.85; P: 9.86-9.108 | LB | Product cross-section and projected time-simplex estimates. Depends on D-3.20 and D-7.3. |
| P-9.9 | Proposition | 9.3 | 94-95 | 9.109-9.111 | LB | Velocity-space box cover after cutting normal 3-components. Depends on D-7.3, D-8.10, D-8.12, and P-9.1. |

### 3.9 Section 10 - algorithm input package

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| P-10.1 | Proposition | 10 | 95-96 | 10.1-10.2 | LB | Replace the initial-link forest by degree-1 or degree-2 pathlike link sets. Depends on P-5.18 and finite forest theory. |
| D-10.3 | Definition | 10 | 96 | - | LB | Layer-interval notation. Depends on D-3.18. |
| P-10.4 | Proposition | 10 | 96-98 | - | LB | Nine structural invariants used by all cutting algorithms.  Property (5) explicitly places every raw particle line in at least one D-3.18 layer and gives the atom-layer/intermediate-layer occurrence laws. Depends on D-3.20, D-3.18, D-3.8, P-7.2, P-10.1, and D-10.3. Property (2) crosses the physical-realization boundary. |

### 3.10 Section 11 - toy algorithms

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| D-11.1 | Definition | 11.1 | 99 | context 11.1 | SUP | Simplified two-layer model. Depends on P-10.4 and D-7.1. |
| D-11.2 | Definition | 11.2 | 102 | - | SUP | Toy model I. Depends on D-11.1. |
| D-11.3 | Definition | 11.2 | 102 | - | SUP | Proper lower molecule M-D. Depends on D-11.1. |
| D-11.4 | Definition | 11.2 | 102 | - | SUP | Cutting algorithm for toy model I. Depends on D-11.2, D-11.3, D-8.3, and D-8.11. |
| L-11.6 | Lemma | 11.2 | 103 | - | SUP | Component bijection after cutting a connected subset from a forest. Depends on D-8.3 and finite forest theory. |
| P-11.7 | Proposition | 11.2 | 104-105 | 11.2-11.4 | SUP | Toy-I elementary-output and 33/4 counts. Depends on D-11.4, L-11.6, and L-11.8. |
| L-11.8 | Lemma | 11.2 | 105 | - | SUP | Restoration and preservation of properness. Depends on D-11.3, D-11.4, and L-11.6. |
| D-11.9 | Definition | 11.3 | 107 | 11.5 | SUP | Toy model I-plus. Depends on D-11.1. |
| D-11.10 | Definition | 11.3 | 108 | - | LB | Toy UP algorithm. Depends on D-8.3 and D-8.11. |
| P-11.12 | Proposition | 11.3 | 109-110 | - | LB | Toy UP monotonicity, elementary outputs, and basic count alternatives. Depends on D-11.10 and L-11.6. |
| D-11.13 | Definition | 11.3 | 110 | - | SUP | Algorithm for toy model I-plus. Depends on D-11.9 and D-11.10. |
| P-11.14 | Proposition | 11.3 | 112-113 | 11.6-11.7 | SUP | Toy-I-plus count bounds. Depends on D-11.13, P-11.12, and L-11.8. |
| D-11.15 | Definition | 11.4 | 114 | 11.8 | SUP | Toy model II. Depends on D-11.9. |
| L-11.16 | Lemma | 11.4 | 114 | - | LB | Existence of a connected no-bottom subset containing exactly two degree-3 atoms. Depends on D-3.5 and tree theory. |
| D-11.17 | Definition | 11.4 | 115 | - | SUP | Toy 3COMPUP algorithm. Depends on L-11.16 and D-11.10. |
| P-11.19 | Proposition | 11.4 | 116-119 | S: 11.9; P: 11.10-11.15 | SUP | Toy-II 33 gain bound. Depends on D-11.15, D-11.17, and L-11.16. |
| D-11.20 | Definition | 11.5 | 119 | 11.16 | SUP | Toy model III. Depends on D-11.1. |
| D-11.21 | Definition | 11.5 | 119 | - | SUP | Toy 2CONNDN cutting algorithm. Depends on D-11.20 and D-8.3. |
| P-11.22 | Proposition | 11.5 | 119 | 11.17 | SUP | Toy-III elementary-output and 2-connection count. Depends on D-11.21 and P-11.12. |
| D-11.23 | Definition | 11.6 | 121 | 11.18-11.19 | SUP | Toy layer-selection process. Depends on P-10.4 and D-10.3. |
| P-11.24 | Proposition | 11.6 | 121-123 | P: 11.20 | LB | Toy reduction from many layers to a two-layer UD model. Depends on D-11.23 and P-10.4. |

### 3.11 Section 12 - reduction to UD molecules

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| D-12.1 | Definition | 12.1 | 127 | - | LB | Full UP and DOWN algorithm. Depends on D-8.3, D-8.11, and D-3.5. |
| P-12.2 | Proposition | 12.1 | 127-129 | P: 12.1 | LB | Full monotonicity, elementary outputs, 4-bound, and guaranteed 33A component. Depends on D-12.1, P-11.12, and L-8.5. |
| P-12.3 | Proposition | 12.1 | 129-132 | 12.2-12.6 | LB | Proof of P-9.7 in the large-root-set case. Depends on P-12.2, P-10.4, P-10.1, and D-9.4. |
| D-12.4 | Definition | 12.2 | 132 | - | LB | Strong degeneracy and primitive 33A pair. Depends on P-10.4 and D-9.4. |
| P-12.5 | Proposition | 12.2 | 132-135 | P: 12.8-12.10 | LB | P-9.7 under many strong-degenerate primitive pairs. Depends on D-12.4, P-12.2, and P-10.4. |
| L-12.6 | Lemma | 12.2 | 135 | - | LB | A nonprimitive 33A component can be split to obtain a good component. Depends on D-12.4 and D-9.4. |
| L-12.7 | Lemma | 12.3 | 136 | 12.12 | LB | Decomposition of a connected rho-at-most-Gamma molecule into at most Gamma-plus-one ordered trees. Depends on D-3.13. |
| D-12.8 | Definition | 12.3 | 137 | - | LB | Layer refinement into thin layers. Depends on P-10.4, L-12.7, and D-8.1. |
| P-12.9 | Proposition | 12.3 | 137-139 | - | LB | Bounds and invariant preservation under layer refinement. Depends on D-12.8, P-10.4, L-12.7, and L-8.5. |
| P-12.10 | Proposition | 12.3 | 139-140 | 12.13 | LB | UP gain over cyclic lower components. Depends on P-12.2 and P-12.9. |
| P-12.11 | Proposition | 12.3 | 140-142 | 12.14-12.22 | LB | Proof of P-9.7 in the large total cyclic-cluster-count case. Depends on P-12.9, P-12.10, and P-10.4. |
| D-12.12 | Definition | 12.4 | 142-143 | 12.23-12.25 | LB | Full layer selection and its scale parameters. Depends on P-10.4 and P-12.9. |
| P-12.13 | Proposition | 12.4 | 143-145 | - | LB | Well-definedness and exceptional-component bounds for layer selection. Depends on D-12.12, P-12.9, and P-10.4. |
| D-12.14 | Definition | 12.4 | 145-146 | - | LB | Two cutting options after layer selection. Depends on D-12.12 and P-12.13. |
| P-12.15 | Proposition | 12.4 | 146-150 | - | LB | Output structure and counts for the two cutting options; produces the UD molecule. Depends on D-12.14, P-12.13, P-12.9, and P-11.24. |
| D-12.16 | Definition | 12.4 | 150 | - | LB | Weakly degenerate atoms and atom pairs. Depends on D-9.4. |
| P-12.17 | Proposition | 12.4 | 150-151 | target 12.11 | LB | Handles an absent lower layer and many weak degeneracies. Depends on D-12.16, P-12.15, P-12.2, and P-10.1. |
| P-12.18 | Proposition | 12.4 | 151 | S: 12.26; P: 13.15-13.24 | LB | Reduced UD gain theorem. Depends on P-12.15, P-13.2, P-13.3, P-13.7, P-13.11, P-13.13, and U-13.5. |

### 3.12 Section 13 - analysis of UD molecules

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| D-13.1 | Definition | 13.1 | 151 | - | LB | Full 2CONNUP algorithm. Depends on the UD structure from P-12.15 and D-8.3. |
| P-13.2 | Proposition | 13.1 | 152-154 | S: 13.1; P: 13.2-13.3 | LB | Gain and loss estimate for 2CONNUP. Depends on D-13.1 and P-12.2. |
| P-13.3 | Proposition | 13.1 | 154-155 | 13.4-13.6 | LB | P-12.18 under many lower components or many 2-connections. Depends on P-13.2 and P-12.15. |
| L-13.4 | Lemma | 13.2 | 156 | - | LB | Ov-connected version of the forest cutting component bijection. Depends on D-8.3 and D-8.4. |
| L-13.5 | Lemma | 13.2 | 156-157 | - | LB | No-C-top analogue of the connected-subset lemma. Depends on L-11.16 and D-8.4. |
| D-13.6 | Definition | 13.2 | 157 | - | LB | Full 3COMPUP algorithm. Depends on L-13.5 and D-12.1. |
| P-13.7 | Proposition | 13.2 | 157-159 | S: 13.7; P: 13.8-13.12 | LB | Full 3COMPUP elementary-output and 33A count. Depends on D-13.6, L-13.4, L-13.5, and P-12.2. |
| D-13.8 | Definition | 13.3 | 159 | - | LB | Ov-proper molecule. Depends on D-8.4. |
| L-13.9 | Lemma | 13.3 | 160 | - | LB | Unique lowest atom in a degree-3 ov-component. Depends on D-13.8 and D-3.5. |
| D-13.10 | Definition | 13.3 | 160 | - | LB | Preprocessing function SELECT. Depends on D-13.8 and L-13.9. |
| P-13.11 | Proposition | 13.3 | 160-162 | - | LB | SELECT produces an ov-proper lower forest with controlled broken UD segments. Depends on D-13.10 and L-13.4. |
| D-13.12 | Definition | 13.4 | 162-163 | - | LB | MAINUD algorithm. Depends on P-12.15, D-13.10, and D-12.1. |
| P-13.13 | Proposition | 13.4 | 163-164 | S: 13.13; P: 13.14 | LB | MAINUD 33/4 count theorem. Depends on D-13.12, P-13.11, and L-13.14. |
| L-13.14 | Lemma | 13.4 | 164-165 | - | LB | Restoration of properness during MAINUD. Depends on D-13.12 and L-13.4. |

### 3.13 Section 14 - Boltzmann approximation

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| D-14.1 | Definition | 14.1 | 170 | - | LB | Rooted tree molecule classes M-n and M-n-star. Depends on D-3.5, D-3.13, and D-3.20. |
| P-14.2 | Proposition | 14.1 | 170-171 | 14.5 | LB | Sign-reversing C/O involution cancelling non-Boltzmann trees. Depends on D-14.1 and the one-atom identity from P-7.5. |
| P-14.3 | Proposition | 14.1 | 171-173 | S: 14.8; P: 14.9-14.13 | LB | Weighted Boltzmann-norm bound for rooted tree molecule integrals. Depends on D-14.1, D-7.3, P-9.8, P-9.9, and E-1.15. |
| P-14.4 | Proposition | 14.2 | 173-174 | S: 14.17-14.20; P: 14.21 | LB | Boltzmann Duhamel expansion indexed by rooted molecule trees. Depends on D-1.4, D-14.1, and P-14.3. |
| P-14.5 | Proposition | 14.2 | 174-175 | S: 14.22; P: 14.23-14.26 | LB | Finite-epsilon collision geometry versus the Boltzmann iterate. Depends on P-14.3, P-14.4, and E-1.29. |

### 3.14 Section 15 - truncation error

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| P-15.1 | Proposition | 15 | 177-178 | 15.1 | LB | Cutting theorem for connected all-C molecules with Gamma less than rho at most 2 Gamma. Depends on P-15.2, P-15.4, P-15.6, P-15.8, and P-15.10. |
| P-15.2 | Proposition | 15.1 | 179-180 | unnumbered G(q); P: 15.6 | EXT | Molecule reformulation of the BFK collision-count bound. Depends on EXT-BFK, D-3.5, and D-3.13. |
| D-15.3 | Definition | 15.1 | 180 | - | LB | Transversal sets and closure sets X-q(A) and X(A). Depends on D-3.5 and D-3.13. |
| P-15.4 | Proposition | 15.1 | 180-182 | - | LB | Structural properties of transversal closure and recollision rank. Depends on D-15.3 and D-3.13. |
| D-15.5 | Definition | 15.1 | 182 | - | LB | TRANSDN and TRANSUP algorithms. Depends on D-15.3, P-15.4, and D-12.1. |
| P-15.6 | Proposition | 15.1 | 182 | - | LB | TRANSDN and TRANSUP 33A/4 counts. Depends on D-15.5 and P-12.2. |
| D-15.7 | Definition | 15.1 | 182-183 | - | LB | SELECT2 preprocessing function. Depends on D-15.3 and D-13.8. |
| P-15.8 | Proposition | 15.1 | 183 | - | LB | SELECT2 produces a proper forest with a controlled selected set. Depends on D-15.7, L-13.4, and P-13.11. |
| D-15.9 | Definition | 15.1 | 183-184 | - | LB | MAINTRUP and MAINTRDN algorithms. Depends on D-15.3, D-15.7, and D-13.12. |
| P-15.10 | Proposition | 15.1 | 184-185 | 15.7-15.9 | LB | Gain and loss estimates for the two MAINTRUP options. Depends on D-15.9, P-15.6, and P-13.13. |

### 3.15 Appendix A numbered result

| Stable ID | Kind | Section | Printed page | Equations | Tier | Frozen content and direct dependencies |
|---|---|---:|---:|---|---|---|
| P-A.1 | Proposition | Appendix A | 188-189 | S: A.3-A.5; P: A.6-A.10 | LB | Propagation of the weighted Bol-beta(t) norm and spatial derivative. Depends on D-1.4, E-1.15, Duhamel estimates, and Gronwall. |

## 4. Load-bearing unnumbered source blocks

These blocks receive stable blueprint IDs even though they are not separately
numbered declarations in the paper. They are not included in the 142-node
count.

| Stable ID | Section and printed pages | Equations | Tier | Role and direct dependencies |
|---|---|---|---|---|
| E-1.15 | 1.1.4, p. 6 | 1.15 | LB | Definition of the weighted Bol-beta norm. Used by T-1, D-1.6, P-14.3, and P-A.1. |
| E-1.29 | 1.5, p. 13 | 1.29 | LB | Uniform Boltzmann norm and spatial-gradient bound derived from the hypotheses of T-1 via P-A.1. |
| U-3-PREVIEW | Section 3 introduction, p. 25 | 3.1-3.2 | BG | Preview form of the cumulant expansion; superseded by P-3.25. |
| U-4-TELESCOPE | 4.3, pp. 34-37 | 4.1, 4.9-4.16 | LB | Layerwise E/T telescoping that constructs D-4.8 and proves decomposition 3.14. |
| U-5.6 | 5.6, pp. 56-61 | 5.83-5.100 | LB | Composition of P-5.16 and P-5.18 into the concrete multi-layer estimates of P-3.25. |
| U-6-ASSEMBLY | p. 62 | 6.6 | LB | Exact implication from P-3.25, P-6.1, P-6.2, and P-6.3 to T-1. |
| U-9.2 | 9.2, pp. 84-90 | 9.52-9.82 | LB | Analytic assembly of P-6.2 from counting, cutting, local estimates, and P-9.7. |
| U-11.7 | 11.7, pp. 123-125 | 11.21 | LB | Accessory ledger: O-atoms, layer refinement, degeneracies, and preprocessing. |
| U-12-REDUCTIONS | 12.2-12.4, pp. 132-151 | 12.7, 12.11 | LB | Named reduction goals used to organize P-9.7. |
| U-13.5 | 13.5, pp. 165-169 | 13.15-13.24 | LB | Six-stage proof of P-12.18 and hence P-9.7. |
| U-14-P6.1 | Section 14, pp. 169-177 | 14.1-14.4, 14.6-14.7, 14.27-14.30 | LB | Leading and subleading decomposition and final proof of P-6.1. |
| U-15-P6.3 | Section 15, pp. 177-179 | 15.2-15.5 | LB | Proof of P-6.3 from P-6.2, P-9.7, and P-15.1. |
| APP-A-P4.5 | Appendix A, pp. 186-188 | A.1-A.2 | EXT | Proof package for P-4.5; imports Alexander-type exceptional-set facts and BFK collision bounds. |

## 5. Explicit background and excluded material

| Source area | Printed pages and equations | Status | Treatment |
|---|---|---|---|
| Sections 1.2-1.4 | pp. 7-13, 1.19-1.28 | BG | Historical review, proof motivation, future directions, and heuristics. Do not create theorem API nodes. |
| Section 2 | pp. 15-25, 2.1-2.13 | BG | Detailed proof overview. Use for documentation and dependency discovery only; authoritative statements are in Sections 3-15. |
| Numbered remarks | throughout | BG or SUP | Not separate declaration nodes. Promote only individual facts actually needed by proofs. |
| Appendix B, Table 3 | p. 189 | DOC | Molecule and physical-trajectory dictionary. Use in design documentation, not theorem closure. |
| Appendix C, Tables 4-7 | pp. 189-190 | DOC | Notation index. Use to generate namespace and notation crosswalks. |
| References | pp. 190-192 | DOC | Bibliographic only, except for the explicit external inputs below. |
| Fixed-s convergence corollary | not a paper-numbered result | project-generated | May be derived from T-1, but must not be represented as a paper source node. |

No numbered corollary occurs in the paper.

## 6. Selected supporting remarks

These are not numbered declaration nodes and do not contribute to the inventory
count. Their mathematical content must nevertheless be tracked when the
corresponding formal proof uses it.

| Stable ID | Paper remark | Supporting content |
|---|---|---|
| R-3.4 | Remark 3.4 | Molecule equivalence classes and label handling. |
| R-3.9 | Remark 3.9 | Nonuniqueness of topological reduction. |
| R-3.14 | Remark 3.14 | Circuit-rank interpretation of the recollision number. |
| R-3.16 | Remark 3.16 | Modified dynamics and finite preimage sums. |
| R-3.21 | Remark 3.21 | Intended meaning of the conditions in D-3.20. |
| R-3.24 | Remark 3.24 | Variables in physical molecule integrals. |
| R-5.4 | Remark 5.4 | Edgewise interaction versus molecule interaction. |
| R-5.8 | Remark 5.8 | Abstract properties sufficient for the Penrose operator. |
| R-5.13 | Remark 5.13 | Averaging over equivalence classes. |
| R-7.6 | Remark 7.6 | A.e. invariance of the rigorous local integral. |
| R-7.7 | Remark 7.7 | C/O collision-kernel symmetry. |
| R-8.6 | Remark 8.6 | Cutting behavior and newly created fixed ends. |
| R-8.7 | Remark 8.7 | Regularity convention for all algorithms. |
| R-8.8 | Remark 8.8 | O-atom deletion preserves the molecule/trajectory correspondence. |
| R-8.15 | Remark 8.15 | Distributional interpretation of cutting factorization. |
| R-8.17 | Remark 8.17 | Component-composition order after cutting. |
| R-9.5 | Remark 9.5 | Explanation of the elementary-component classification. |
| R-9.6 | Remark 9.6 | Expected elementary outputs of the cutting algorithms. |
| R-10.2 | Remark 10.2 | Replacement of original initial links after P-10.1. |
| R-10.5 | Remark 10.5 | Convexity and connectivity facts for layer intervals. |
| R-10.6 | Remark 10.6 | Full components after cutting a subset as free. |
| R-10.7 | Remark 10.7 | Convention for ignoring completed elementary components. |

## 7. External-result nodes

### EXT-ALEXANDER

| Field | Value |
|---|---|
| Source | Alexander [1] |
| Consumed by | P-1.2, P-4.5, APP-A-P4.5 |
| Required contract | A.e. existence and uniqueness; exceptional simultaneous or pathological collisions are null; regular hard-sphere flow behavior; measure preservation and usable flow semantics |
| Trust policy | Explicit Prop-valued input or witness structure; never a global axiom or hidden instance |

### EXT-BFK

| Field | Value |
|---|---|
| Source | Burago-Ferleger-Kononenko [15] |
| Consumed by | P-4.5, APP-A-P4.5, P-15.2 |
| Required contract | Dimension-and-particle-count dependent finite collision upper bound |
| Trust policy | Explicit Prop-valued input or witness structure; never a global axiom or hidden instance |

## 8. Initial statement-freeze subset

| Node | Statement-freeze requirement |
|---|---|
| T-1 | Freeze the quantifier order, theta as a function only of dimension, allowed dependencies of epsilon-zero, uniformity in time and particle count, exact rescaling, and the non-overlap indicator. |
| P-3.25 | Freeze exact outputs 3.14-3.20, layer ranges, molecule classes, equivalence-class multiplicities, and all error terms. |
| P-6.1 | Freeze the inductive definition of fA, weighted norm beta-l, exponent theta-l, and layerwise statement. |
| P-6.2 | Preserve the explicit hypothesis that P-6.1 holds at all earlier layers. Do not silently state an unconditional stronger theorem. |
| P-6.3 | Record its dependence on the Err1 estimate from P-6.2, P-9.7, and P-15.1. |
| P-9.7 | Freeze both an abstract theorem from algorithm invariants and the concrete paper theorem obtained by instantiating P-10.4. |
| P-10.4 | Freeze an abstract nine-field invariant record separately from the physical-realization theorem proving that record. |
| P-15.1 | Freeze the all-C, connectedness, size, and Gamma less than rho at most 2 Gamma hypotheses, subcase bound, and gain/loss conclusion. |
| P-1.2, P-4.5, P-15.2 | Freeze explicit external-input arguments and conditional theorem naming. |
| P-A.1 | Freeze positivity, decreasing beta(t), derivative bound, weighted hypotheses, and constant dependencies. |
| U-6-ASSEMBLY | Freeze the exact page-62 algebraic implication, including layer-error iteration, particle-count bookkeeping, and the non-overlap error. |

## 9. Import-boundary consequences

The source DAG is acyclic only if the following distinctions are preserved:

1. P-3.25 is upstream of P-6.1, P-6.2, and P-6.3; the finite cutting track does not
   contribute to P-3.25.
2. Reusable Section 9 estimates and abstract cutting theorems sit below both
   P-6.1 and P-6.2.
3. P-6.2 is proved as a conditional step using earlier-layer P-6.1 estimates.
4. P-6.3 is placed after P-6.1 and P-6.2.
5. The pure cutting theorem consumes an abstract P-10.4 invariant record.
   The physical theorem constructing that record is a separate adapter.
6. Definitions of good, normal, bad, degeneracy, and operation syntax must be
   in low-level syntax modules. Their analytic estimates must not be imported
   by the pure cutting implementation.


## Section 10 continuation source map (2026-09-17)

The precise scope and declaration inventory are in
[SECTION10_CONTINUATION.md](SECTION10_CONTINUATION.md).

| Source statement | New constructive interface | Boundary |
|---|---|---|
| Equation (1.32), p14; P7.2 size argument, p63; P10.4(1), p96 | Literal real scales, ceiling-after-evaluation inclusion, original atom/line/total size and actual rho bounds | Regular source clauses; fixed dimension/layers and explicit Gamma-smallness; no total enumeration |
| P10.1 and R10.2, pp95--96 | Uniform original-factor finite-sum majorant and candidate count from derived H0/rho bounds | Threshold before all molecules and positions; original boundary conventions |
| P10.4(2) and footnote 11, pp96--97 | Actual regular-reduction NoTwo; uniform bottom-AE version; actual regular-measure zero contribution for violations | Euclidean physical realization or actual integral relevance, not arbitrary bare membership |
| P10.4(3), pp96--97 | Exact disjoint maximal-segment partition of the literal cycle, existing layer C-skeleton bonds, original C-endpoints in one actual anchor cluster | Common exact forest clause; regular and error, including error top |
| D5.7(3b), p41; D5.11, p48; error reconstruction after (5.95), p59; P10.4(4), pp96--97 | Complete exact-cluster transport and actual retained Case 2 top bounds | General multi-layer source-to-cut construction remains open |
| P12.2(1), pp127--128 | Existing reachable-UP piece shapes, with NoTwo derived physically or a zero-contribution alternative | Fullness and actual execution inputs remain |
| R10.6, pp98--99; D8.3 and R8.6, pp68--70 | General O-aware fixed-port propagation, literal surviving-bond reader, full-component equality and new-component fixed-port witness; actual C-output adapter | General O standalone assembly remains a Section 8 dependency; original empty ends go to free output |
| R10.7, p99 | Reachable remaining-set inclusion, permanent exclusion, disjoint valid-run cuts, original-identity final atom equivalence for actual recursive executor | Existing UpInvariant for disjoint cuts; actual execution supplied; no cross-side degree equality |

The final [sentence-level checklist](SECTION10_SOURCE_CHECKLIST.md) also
records the reused exact occurrence/root interfaces and the external
Definition 12.8 thin-layer boundary.
