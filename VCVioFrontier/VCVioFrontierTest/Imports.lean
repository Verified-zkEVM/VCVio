/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import VCVioFrontier
import Lean.Elab.Command

/-! # Import boundary of the machine and security bridges -/

run_cmd do
  for mod in (← Lean.getEnv).header.moduleNames do
    if mod.getRoot == `Examples || mod.getRoot == `VCVioFrontierExamples then
      throwError "The reusable Frontier bridge imports example module {mod}"
