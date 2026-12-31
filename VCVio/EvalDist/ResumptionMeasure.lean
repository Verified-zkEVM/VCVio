/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Resumption.Measure
public import ToMathlib.MeasureTheory.Measure.Monotone
public import VCVio.EvalDist.MeasureSemantics

/-!
# Measure semantics of resumptions

This module exports PolyFun's `PFunctor.Resumption` measures alongside VCVio's measure semantics.
With discrete answers, `truncateMeasure` records the query cutoff as `none`, `outputMeasure`
discards the cutoff mass, and `returnedMeasure` gives the limiting distribution of returned values.
On a measurable event, `returnedMeasure_apply` computes its probability as the supremum over
the finite query bounds.
-/
