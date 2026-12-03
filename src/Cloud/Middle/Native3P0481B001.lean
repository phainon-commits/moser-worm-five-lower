import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0481B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (481,598,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01LLL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR01LLR : native3View.lookup (481,605,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01LRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR01LRR : native3View.lookup (481,605,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (481,605,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02LLL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR02LLR : native3View.lookup (481,605,2,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,2,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR02LRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR02LRR : native3View.lookup (481,605,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (481,605,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR03LLL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR03LLR : native3View.lookup (481,605,4,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,4,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR03LRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR03LRR : native3View.lookup (481,605,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,5,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done))) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (481,605,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5, 6, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 8, 1, 6, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (481,605,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05LLL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR05LLR : native3View.lookup (481,605,6,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,6,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR05LRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR05LRR : native3View.lookup (481,605,7,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,7,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (481,605,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR06LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR06LLL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 6, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR06LRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR06LRR : native3View.lookup (481,605,8,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,8,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR06RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 3, 6, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR06RRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

theorem exactR06RRR : native3View.lookup (481,605,9,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,9,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (481,605,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR07LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR07LLL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR07LLR : native3View.lookup (481,605,10,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,10,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR07LRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

theorem exactR07LRR : native3View.lookup (481,605,11,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,11,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR07RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR07RRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

theorem exactR07RRR : native3View.lookup (481,605,12,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,12,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (481,605,6,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5, 6, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR08RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 5, 6, 10, 11]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done .done)) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR08RRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

theorem exactR08RRR : native3View.lookup (481,605,13,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,605,13,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (481,605,7,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(198078657056796327,205152894808824767),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09LL : Box := [(56593902016227524,66026219018932111),(198078657056796327,205152894808824767),(212227132560853208,219301370312881648),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done .done)) .done))

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(56593902016227524,66026219018932111),(198078657056796327,205152894808824767),(219301370312881648,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09LRL : Box := [(56593902016227524,66026219018932111),(198078657056796327,205152894808824767),(219301370312881648,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR09LRL : native3View.lookup (481,682,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,682,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(56593902016227524,66026219018932111),(198078657056796327,205152894808824767),(219301370312881648,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR09LRR : native3View.lookup (481,682,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,682,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨9669035019469056,[1, 4, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨53387481046112512,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9001077972346368,[8, 1, 3, 6, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (481,682,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,219301370312881648),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,219301370312881648),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 12, 9, 1, 5, 6, 10]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,219301370312881648),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,219301370312881648),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 12, 1, 5, 6, 10, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(212227132560853208,219301370312881648),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 12, 9, 1, 5, 6, 10]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (481,705,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR11LLL : Box := [(70742377520284405,75458536021636699),(198078657056796327,205152894808824767),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR11LLL : native3View.lookup (481,726,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,726,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨33309591179348992,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨38748002858578944,[1, 3, 4, 0, 2, 8]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨33309591179348992,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨38748002858578944,[1, 3, 4, 0, 2, 8]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RLL : Box := [(70742377520284405,75458536021636699),(198078657056796327,205152894808824767),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR11RLL : native3View.lookup (481,726,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,726,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨33309591179348992,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨38748002858578944,[1, 3, 4, 0, 2, 8]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨33309591179348992,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨38748002858578944,[1, 3, 4, 0, 2, 8]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (481,726,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨46666640711821056,[10, 0, 11, 2, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12219138124397056,[10, 0, 11, 2, 12, 9, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10017561883042560,[11, 2, 9, 1, 3, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3154253318667264,[0, 2, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12LRL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨46666640711821056,[10, 0, 11, 2, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12219138124397056,[10, 0, 11, 2, 12, 9, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10017561883042560,[11, 2, 9, 1, 3, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3154253318667264,[0, 2, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR12LRR : native3View.lookup (481,921,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,921,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨46666640711821056,[10, 0, 11, 2, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12219138124397056,[10, 0, 11, 2, 12, 9, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10017561883042560,[11, 2, 9, 1, 3, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3154253318667264,[0, 2, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (481,921,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13LLL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨46666640711821056,[10, 0, 11, 2, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12219138124397056,[10, 0, 11, 2, 12, 9, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10017561883042560,[11, 2, 9, 1, 3, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3154253318667264,[0, 2, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13LRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨46666640711821056,[10, 0, 11, 2, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12219138124397056,[10, 0, 11, 2, 12, 9, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10017561883042560,[11, 2, 9, 1, 3, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3154253318667264,[0, 2, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR13LRR : native3View.lookup (481,921,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,921,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨46666640711821056,[10, 0, 11, 2, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12219138124397056,[10, 0, 11, 2, 12, 9, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10017561883042560,[11, 2, 9, 1, 3, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3154253318667264,[0, 2, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (481,921,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 9, 1, 3, 5, 6, 10, 11]⟩,(.cut 2 7 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 3, 5, 6, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR14LRL : native3View.lookup (481,921,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,921,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 3, 5, 6, 10, 11]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨46666640711821056,[10, 0, 11, 2, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12219138124397056,[10, 0, 11, 2, 12, 9, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10017561883042560,[11, 2, 9, 1, 3, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3154253318667264,[0, 2, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (481,921,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨46666640711821056,[10, 0, 11, 2, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12219138124397056,[10, 0, 11, 2, 12, 9, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10017561883042560,[11, 2, 9, 1, 3, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3154253318667264,[0, 2, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR15LLR : native3View.lookup (481,921,3,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,921,3,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨46666640711821056,[10, 0, 11, 2, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12219138124397056,[10, 0, 11, 2, 12, 9, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10017561883042560,[11, 2, 9, 1, 3, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3154253318667264,[0, 2, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨46666640711821056,[10, 0, 11, 2, 9, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12219138124397056,[10, 0, 11, 2, 12, 9, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10017561883042560,[11, 2, 9, 1, 3, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3154253318667264,[0, 2, 9, 1, 3, 4, 10]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (481,921,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0481B001
