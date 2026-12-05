import graph.trace.free
import graph.vertical.initial.global.pairing
import graph.gram_positive_rank_one_decomposition

/-!
# Diagonal mixed root wick

This module collects the following parts, each in its own section:

- `tracefree_diagonal_wick`: Actual signed Wick expansion of traceless diagonal output roots
- `diagonal_mixed_root_wick`: Genuine scalar and trace-free roots in one original-factor Wick model
-/

/-! ## `tracefree_diagonal_wick` -/

section

/-! # Actual signed Wick expansion of traceless diagonal output roots

All existing factors and their Hermite colors remain literal.  Each
additional output root is a new degree-two Hermite factor.  Its genuine
trace-free coordinate projector is summed with its sign before any
absolute value or counting estimate.  No normal-pattern count is assumed.
-/

open MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalTraceFreeDiagonalWick
open GramRankOne InitialWrapHermite

variable {A B : Type*} [Fintype A] [Fintype B] {d m : ℕ}

noncomputable def rootWeight (out c : B → Fin d) : ℝ :=
  ∏b,traceFreeDiagonalWeight (out b) (c b)

end EllipsoidFitting.Graph.VerticalTraceFreeDiagonalWick

end

/-! ## `diagonal_mixed_root_wick` -/

section

/-! # Genuine scalar and trace-free roots in one original-factor Wick model

A `none` root is the actual squared sample norm, including its constant
Hermite sector. A `some a` root is the actual traceless diagonal feature at
a. Both retain their original factors and signed coordinate projectors.
-/

open MeasureTheory Polynomial Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalDiagonalMixedRootWick
open GramRankOne InitialWrapHermite

variable {A B : Type*} [Fintype A] [Fintype B] {d m : ℕ}

abbrev RootKind (d : ℕ) := Option (Fin d)

noncomputable def rootValue (v : Fin m → Fin d → ℝ) (s : Fin m) : RootKind d → ℝ
  | none=>sampleNormVector v s
  | some a=>traceFreeDiagonalCoordinate v s a

end EllipsoidFitting.Graph.VerticalDiagonalMixedRootWick

end
