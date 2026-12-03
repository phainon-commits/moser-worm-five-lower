import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0737B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 10, 11]⟩,(.cut 3 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (737,65,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01LRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR01LRL : native3View.lookup (737,65,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,65,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR01LRR : native3View.lookup (737,65,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,65,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (737,65,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02LL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,183930181552739446),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02LRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR02LRL : native3View.lookup (737,65,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,65,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR02LRR : native3View.lookup (737,65,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,65,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (737,65,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR03LRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR03LRL : native3View.lookup (737,65,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,65,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 8, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (737,65,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR04LRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR04LRL : native3View.lookup (737,65,5,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,65,5,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR04LRR : native3View.lookup (737,65,6,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,65,6,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR04RL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR04RRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR04RRL : native3View.lookup (737,65,7,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,65,7,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (737,65,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05LRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR05LRL : native3View.lookup (737,65,8,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,65,8,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR05LRR : native3View.lookup (737,65,9,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,65,9,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (737,65,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR06LLL : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 8, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 7 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 2, 12, 9, 1, 3, 5, 4, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨8056877383676416,[9, 1, 3, 4, 10, 0, 11, 2]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49576389289801472,[10, 11, 2, 12, 9, 3]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14424327364450048,[11, 2, 9, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR06RLL : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 8, 9, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 2, 12, 9, 1, 3, 5, 4, 10]⟩,(.cut 3 9 true (.side 12 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨8056877383676416,[9, 1, 3, 4, 10, 0, 11, 2]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49576389289801472,[10, 11, 2, 12, 9, 3]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14424327364450048,[11, 2, 9, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (737,130,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR07LLL : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 8, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 2, 8, 1, 3, 5, 4, 10]⟩,(.cut 3 8 true (.side 8 true) (.cut 0 2 true (.side 8 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) .done .done)))) .done) .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨8056877383676416,[9, 1, 3, 4, 10, 0, 11, 2]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49576389289801472,[10, 11, 2, 12, 9, 3]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14424327364450048,[11, 2, 9, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-4305441243766195,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨8056877383676416,[9, 1, 3, 4, 10, 0, 11, 2]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49576389289801472,[10, 11, 2, 12, 9, 3]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14424327364450048,[11, 2, 9, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (737,130,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR08LLL : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

theorem exactR08LLL : native3View.lookup (737,130,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,130,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 1, 5, 6, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨8056877383676416,[9, 1, 3, 4, 10, 0, 11, 2]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49576389289801472,[10, 11, 2, 12, 9, 3]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14424327364450048,[11, 2, 9, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 8, 1, 5, 6, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 3 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,75458536021636699),(226375608064910089,240524083568966969),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-4305441243766195,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨8056877383676416,[9, 1, 3, 4, 10, 0, 11, 2]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49576389289801472,[10, 11, 2, 12, 9, 3]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14424327364450048,[11, 2, 9, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (737,130,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR09L : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR09RL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR09RRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR09RRL : native3View.lookup (737,132,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,132,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (737,132,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 10, 11]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 8, 1, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (737,132,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,75458536021636699),(226375608064910089,240524083568966969),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 8, 1, 5, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (737,132,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR12L : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 10, 11]⟩,(.cut 3 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (737,277,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR13L : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR13LL : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR13LLL : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,183930181552739446),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(183930181552739446,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR13LLR : native3View.lookup (737,277,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,277,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 5, 10, 11]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (737,277,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR14L : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR14RL : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 8, 1, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (737,277,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR15L : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR15LL : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR15LLL : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR15LLR : native3View.lookup (737,277,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,277,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,75458536021636699),(240524083568966969,254672559073023850),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (737,277,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0737B000
