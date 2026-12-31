/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public import ToCslib.Topology.Algebra.InfiniteSum.Option
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Infinite sums over `Option`

Re-export `tsum_option` from ToCslib. Its summability hypothesis is on `f ∘ some`,
which drops the term at `none`.
-/
