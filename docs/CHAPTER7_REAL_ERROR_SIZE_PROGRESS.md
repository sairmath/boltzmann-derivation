# Original real error-F size and rho bounds

[Section10RealErrorSize](../Boltzmann/Estimates/Section10RealErrorSize.lean) uses the accepted narrow-replacement real error source and its proved inclusion in the existing bounded exact-error carrier. The old complete raw atom and line bounds, together with the SAME original real-scale arithmetic, give logarithmic bounds for all original C/O atoms and all particle lines. The existing size exponent depends only on dimension and layer count; the original epsilon is retained.

The original Definition-3.6 atom and particle-line readers consequently satisfy Proposition 10.4(1)'s displayed size bound. The already proved generic count-to-rho inequality gives the original Definition-7.1 rho bound. The same existing floor-log line catalogue and the original initial-link support bounds follow. No top clause D, artificial epsilon, root-label change or sharp counting conclusion is a premise.

## Reuse and minimal visibility change

The needed parameter estimates already existed in [Section10RealScaleSize](../Boltzmann/Estimates/Section10RealScaleSize.lean). Exactly three declarations become public: `realScale_layer_index_bound`, `ceilParameter_line_bound` and `ceilParameter_atom_bound`. Their statements, proofs, line positions and constants are unchanged. This avoids copying the finite-layer ceiling arithmetic. All existing public declarations and their registry entries remain as before; only the three newly public interfaces are added.

The existing module is rechecked because its visibility changed. No unchanged old proof module is recompiled. One NEW source has 127 lines and six public consumer theorems; the existing file has precisely three private-to-public changes. Both strict default-resource checks pass on their first attempt, and nine newly public declarations are audited. Exact old/new source hashes, before-source, minimal diff, receipts, direct-dependency hashes and registry evidence are recorded in `tmp/CHAPTER7_REAL_ERROR_SIZE_BATCH`. Before the visibility edit, controlled reuse verified 248 old recursive source/configuration files against accepted integration commit `538100c0b8c688802c358bf9f1cda35d09ca8962`; no compiled object was copied.

## Remaining scope

These are the actual numerical carrier/rho bounds, not a count of fixed-size/rho molecule classes. The earlier original real error root-fiber finiteness and complete enumeration are reused. The sharp Proposition-7.2 error-family cardinality estimate still needs the complete profile-code injection and its numerical assembly without adding top clause D. Geometric/analytic consumers and the separate (7.8) sign remain open. Independent review and integration are pending.
