import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0496B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done .done))

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (496,41,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 5, 1, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 6, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done)))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (496,41,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]

def boxR02LL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 6, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (496,41,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR03RRL : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR03RRL : native3View.lookup (496,41,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(496,41,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR03RRR : native3View.lookup (496,41,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(496,41,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (496,41,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 5, 6, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(21757574346970226,32636361520455339),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR04RL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(21757574346970226,32636361520455339),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(21757574346970226,32636361520455339),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 5, 6, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (496,41,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR05LLL : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

theorem exactR05LLL : native3View.lookup (496,41,2,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(496,41,2,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

theorem exactR05LLR : native3View.lookup (496,41,3,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(496,41,3,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 5, 6, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 5, 6, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (1,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done) .done))

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR05RRL : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR05RRL : native3View.lookup (496,41,4,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(496,41,4,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 5, 6, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done))

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (496,41,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(113187804032455044,141484755040568805),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR06LLL : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 1, 3, 6, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 1, 3, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR06LRL : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 9, 1, 3, 6, 4, 10]⟩,(.cut 2 6 true (.side 9 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (496,132,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR07LLL : Box := [(70742377520284405,73100456770960552),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR07LLL : native3View.lookup (496,155,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(496,155,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(70742377520284405,73100456770960552),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 9, 1, 3, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done .done)))

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,73100456770960552),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 3, 6, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done) .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,73100456770960552),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (496,155,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 6, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,73100456770960552),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR08LRL : Box := [(70742377520284405,73100456770960552),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 6, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(70742377520284405,73100456770960552),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(14958332363542030,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 3, 6, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (496,155,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(113187804032455044,141484755040568805),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨43088434938658560,[5, 3, 7, 0, 8, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10737694270219776,[4, 0, 8, 2, 5, 1, 3]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12032597591334912,[0, 2, 3, 6]⟩,.terminal⟩,⟨⟨6198867237714688,[0, 2, 5, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,75458536021636699),(127336279536511924,141484755040568805),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(127336279536511924,141484755040568805),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 3, 6, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,75458536021636699),(127336279536511924,141484755040568805),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨43088434938658560,[5, 3, 7, 0, 8, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10737694270219776,[4, 0, 8, 2, 5, 1, 3]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12032597591334912,[0, 2, 3, 6]⟩,.terminal⟩,⟨⟨6198867237714688,[0, 2, 5, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (496,160,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(113187804032455044,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨43088434938658560,[5, 3, 7, 0, 8, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10737694270219776,[4, 0, 8, 2, 5, 1, 3]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12032597591334912,[0, 2, 3, 6]⟩,.terminal⟩,⟨⟨6198867237714688,[0, 2, 5, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR10RL : Box := [(70742377520284405,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR10RLL : Box := [(70742377520284405,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

theorem exactR10RLL : native3View.lookup (496,160,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(496,160,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(70742377520284405,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 3, 6, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(70742377520284405,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨43088434938658560,[5, 3, 7, 0, 8, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10737694270219776,[4, 0, 8, 2, 5, 1, 3]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12032597591334912,[0, 2, 3, 6]⟩,.terminal⟩,⟨⟨6198867237714688,[0, 2, 5, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (496,160,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(141484755040568805,169781706048682566),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR11LL : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 1, 10, 11, 0]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 3, 10]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (496,199,0,0) = some boxR11 := by native_decide
end FifthStrict.CloudMiddle.Native3P0496B000
