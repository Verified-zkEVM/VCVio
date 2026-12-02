module

public meta import Examples.Widgets.GameHop.Hints
public meta import Examples.Widgets.GameHop.Registry
public meta import Examples.Widgets.GameHop.Infer

/-!
# Diagram lookup

The function the game-hop panel calls to find a module's diagram, an alias of
`inferDiagramForModule?`.
-/

public meta section

namespace VCVioWidgets
namespace GameHop

/-- Compatibility wrapper while the panel transitions to inferred diagrams. -/
abbrev diagramForModule? := inferDiagramForModule?

end GameHop
end VCVioWidgets
