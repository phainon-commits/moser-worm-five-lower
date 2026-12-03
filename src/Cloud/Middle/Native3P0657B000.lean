import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0657B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(226375608064910089,282969510081137611),(198078657056796327,226375608064910089),(-21757574346970227,0),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(226375608064910089,254672559073023850),(198078657056796327,226375608064910089),(-21757574346970227,0),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def boxR00LL : Box := [(56593902016227524,66026219018932111),(226375608064910089,254672559073023850),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def boxR00LLL : Box := [(56593902016227524,66026219018932111),(226375608064910089,254672559073023850),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

theorem exactR00LLL : native3View.lookup (657,121,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(657,121,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(56593902016227524,66026219018932111),(226375608064910089,254672559073023850),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]

theorem exactR00LLR : native3View.lookup (657,121,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(657,121,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,66026219018932111),(226375608064910089,254672559073023850),(198078657056796327,226375608064910089),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def boxR00LRL : Box := [(56593902016227524,66026219018932111),(226375608064910089,254672559073023850),(198078657056796327,226375608064910089),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

theorem exactR00LRL : native3View.lookup (657,121,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(657,121,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,66026219018932111),(226375608064910089,254672559073023850),(198078657056796327,226375608064910089),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 2, 12, 9, 1, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,66026219018932111),(254672559073023850,282969510081137611),(198078657056796327,226375608064910089),(-21757574346970227,0),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def boxR00RL : Box := [(56593902016227524,66026219018932111),(254672559073023850,282969510081137611),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def boxR00RLL : Box := [(56593902016227524,66026219018932111),(254672559073023850,282969510081137611),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

theorem exactR00RLL : native3View.lookup (657,121,3,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(657,121,3,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,66026219018932111),(254672559073023850,282969510081137611),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 2, 12, 9, 1, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,66026219018932111),(254672559073023850,282969510081137611),(198078657056796327,226375608064910089),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-27196967933712784,-24477271140341506),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 2, 12, 9, 1, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (657,121,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 1, 10]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR01RLL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(169781706048682566,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

theorem exactR01RLR : native3View.lookup (657,237,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(657,237,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 10]⟩,(.cut 3 6 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (657,237,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 1, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)]

def boxR02RL : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

def boxR02RLL : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(169781706048682566,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 1, 5, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(169781706048682566,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (657,237,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(337794852659358022,339563412097365133),(212227132560853208,226375608064910089),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,10878787173485113),(-8610882487532389,0)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(337794852659358022,339563412097365133),(212227132560853208,226375608064910089),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-8610882487532389,0)]

def boxR03LL : Box := [(56593902016227524,58951981266903670),(337794852659358022,339563412097365133),(212227132560853208,226375608064910089),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,58951981266903670),(337794852659358022,339563412097365133),(212227132560853208,226375608064910089),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def boxR03LRL : Box := [(56593902016227524,58951981266903670),(337794852659358022,339563412097365133),(212227132560853208,219301370312881648),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(56593902016227524,58951981266903670),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 5, 10]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,58951981266903670),(337794852659358022,339563412097365133),(212227132560853208,226375608064910089),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (657,527,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done .done)))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (657,586,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 5]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 9 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (657,586,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def boxR06LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (657,586,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,0)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR07LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (657,592,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,0)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR08LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR08LRL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR08LRR : native3View.lookup (657,592,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(657,592,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5]⟩,(.rotate 2 .terminal)⟩] (.branch (0,1) .done (.branch (2,1) .done (.branch (2,3) .done .done)))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (657,592,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,0)]

def boxR09L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR09LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (657,592,2,0) = some boxR09 := by native_decide
end FifthStrict.CloudMiddle.Native3P0657B000
