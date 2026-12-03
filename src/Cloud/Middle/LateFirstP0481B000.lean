import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0481B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,191004419304767886),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(191004419304767886,194541538180782106),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 5, 6, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,0) .done (.branch (0,1) .done (.branch (2,0) (.branch (1,0) (.branch (0,3) .done .done) .done) .done))) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (481,605,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(183930181552739446,191004419304767886),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(191004419304767886,194541538180782106),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01RRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(194541538180782106,196310097618789216),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR01RRRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR01RRRLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]

def ruleR01RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 3, 5, 6, 10, 0]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RRRLL : EfficientHigh.check ruleR01RRRLL boxR01RRRLL = true := by decide +kernel

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLL boxR01RRRLL).symm.trans geometryR01RRRLL) hit

def boxR01RRRLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def ruleR01RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 12, 9, 1, 5, 6, 10]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RRRLR : EfficientHigh.check ruleR01RRRLR boxR01RRRLR = true := by decide +kernel

theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLR boxR01RRRLR).symm.trans geometryR01RRRLR) hit

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 8 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right

def boxR01RRRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR01RRRRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR01RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01RRRRL : EfficientHigh.check ruleR01RRRRL boxR01RRRRL = true := by decide +kernel

theorem areaR01RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRL boxR01RRRRL).symm.trans geometryR01RRRRL) hit

def boxR01RRRRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR01RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 3, 5, 6, 10]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR01RRRRR : EfficientHigh.check ruleR01RRRRR boxR01RRRRR = true := by decide +kernel

theorem areaR01RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRR boxR01RRRRR).symm.trans geometryR01RRRRR) hit

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRR 8 hit with left | right
  · exact areaR01RRRRL p w left
  · exact areaR01RRRRR p w right

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 7 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (481,605,9,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(198078657056796327,212227132560853208),(198078657056796327,212227132560853208),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4145345122484606),(-10878787173485114,-5439393586742557),(-8610882487532389,-4166118606269800)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 9, 1, 3, 6, 4, 10]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (481,1128,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-238880291722956),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-238880291722956),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-238880291722956),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03LLL : Box := [(61310060517579817,63668139768255964),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-238880291722956),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 5, 6, 10, 11]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,0) (.branch (1,0) (.branch (2,1) .done .done) .done) .done)) .done)

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit

def boxR03LLR : Box := [(61310060517579817,63668139768255964),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-238880291722956),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 9, 1, 5, 6, 10, 11]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(63668139768255964,66026219018932111),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-238880291722956),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-238880291722956),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (481,1128,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-238691500826576),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-238691500826576),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-238691500826576),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit

def boxR04LR : Box := [(63668139768255964,66026219018932111),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-238691500826576),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-238691500826576),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (481,1128,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LL : Box := [(66026219018932111,68384298269608258),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LRL : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LRLL : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LRLLL : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 12, 1, 3, 6, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR05LRLLL : EfficientHigh.check ruleR05LRLLL boxR05LRLLL = true := by decide +kernel

theorem areaR05LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLLL boxR05LRLLL).symm.trans geometryR05LRLLL) hit

def boxR05LRLLR : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05LRLLRL : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05LRLLRLL : Box := [(68384298269608258,69563337894946331),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LRLLRLL : EfficientHigh.check ruleR05LRLLRLL boxR05LRLLRLL = true := by decide +kernel

theorem areaR05LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLLRLL boxR05LRLLRLL).symm.trans geometryR05LRLLRLL) hit

def boxR05LRLLRLR : Box := [(69563337894946331,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05LRLLRLRL : Box := [(69563337894946331,70742377520284405),(198078657056796327,205152894808824767),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 1, 3, 6, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLLRLRL : EfficientHigh.check ruleR05LRLLRLRL boxR05LRLLRLRL = true := by decide +kernel

theorem areaR05LRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLLRLRL boxR05LRLLRLRL).symm.trans geometryR05LRLLRLRL) hit

def boxR05LRLLRLRR : Box := [(69563337894946331,70742377520284405),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05LRLLRLRRL : Box := [(69563337894946331,70742377520284405),(205152894808824767,212227132560853208),(212227132560853208,219301370312881648),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LRLLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 6, 10]⟩,.terminal⟩] .done

theorem geometryR05LRLLRLRRL : EfficientHigh.check ruleR05LRLLRLRRL boxR05LRLLRLRRL = true := by decide +kernel

theorem areaR05LRLLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLLRLRRL boxR05LRLLRLRRL).symm.trans geometryR05LRLLRLRRL) hit

def boxR05LRLLRLRRR : Box := [(69563337894946331,70742377520284405),(205152894808824767,212227132560853208),(219301370312881648,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05LRLLRLRRRL : Box := [(69563337894946331,70742377520284405),(205152894808824767,212227132560853208),(219301370312881648,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-5695787116408461),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LRLLRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR05LRLLRLRRRL : EfficientHigh.check ruleR05LRLLRLRRRL boxR05LRLLRLRRRL = true := by decide +kernel

theorem areaR05LRLLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLLRLRRRL boxR05LRLLRLRRRL).symm.trans geometryR05LRLLRLRRRL) hit

def boxR05LRLLRLRRRR : Box := [(69563337894946331,70742377520284405),(205152894808824767,212227132560853208),(219301370312881648,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-5695787116408461,-2780691745284533),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LRLLRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LRLLRLRRRR : EfficientHigh.check ruleR05LRLLRLRRRR boxR05LRLLRLRRRR = true := by decide +kernel

theorem areaR05LRLLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLLRLRRRR boxR05LRLLRLRRRR).symm.trans geometryR05LRLLRLRRRR) hit

theorem areaR05LRLLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLLRLRRR 6 hit with left | right
  · exact areaR05LRLLRLRRRL p w left
  · exact areaR05LRLLRLRRRR p w right

theorem areaR05LRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLLRLRR 2 hit with left | right
  · exact areaR05LRLLRLRRL p w left
  · exact areaR05LRLLRLRRR p w right

theorem areaR05LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLLRLR 1 hit with left | right
  · exact areaR05LRLLRLRL p w left
  · exact areaR05LRLLRLRR p w right

theorem areaR05LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLLRL 0 hit with left | right
  · exact areaR05LRLLRLL p w left
  · exact areaR05LRLLRLR p w right

def boxR05LRLLRR : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LRLLRR : EfficientHigh.check ruleR05LRLLRR boxR05LRLLRR = true := by decide +kernel

theorem areaR05LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLLRR boxR05LRLLRR).symm.trans geometryR05LRLLRR) hit

theorem areaR05LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLLR 4 hit with left | right
  · exact areaR05LRLLRL p w left
  · exact areaR05LRLLRR p w right

theorem areaR05LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLL 8 hit with left | right
  · exact areaR05LRLLL p w left
  · exact areaR05LRLLR p w right

def boxR05LRLR : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LRLRL : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 12, 1, 3, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05LRLRL : EfficientHigh.check ruleR05LRLRL boxR05LRLRL = true := by decide +kernel

theorem areaR05LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRL boxR05LRLRL).symm.trans geometryR05LRLRL) hit

def boxR05LRLRR : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR05LRLRR : EfficientHigh.check ruleR05LRLRR boxR05LRLRR = true := by decide +kernel

theorem areaR05LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRR boxR05LRLRR).symm.trans geometryR05LRLRR) hit

theorem areaR05LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLR 8 hit with left | right
  · exact areaR05LRLRL p w left
  · exact areaR05LRLRR p w right

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRL 5 hit with left | right
  · exact areaR05LRLL p w left
  · exact areaR05LRLR p w right

def boxR05LRR : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2780691745284533),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (481,1142,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1821652726651777),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1821652726651777),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def boxR06LL : Box := [(66026219018932111,68384298269608258),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1821652726651777),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1821652726651777),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def boxR06LRL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1821652726651777),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def boxR06LRLL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1821652726651777),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def ruleR06LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 2, 12, 9, 1, 3, 5, 6, 10]⟩,(.cut 3 9 true (.side 12 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR06LRLL : EfficientHigh.check ruleR06LRLL boxR06LRLL = true := by decide +kernel

theorem areaR06LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLL boxR06LRLL).symm.trans geometryR06LRLL) hit

def boxR06LRLR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1821652726651777),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def ruleR06LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 8, 1, 3, 6, 10]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR06LRLR : EfficientHigh.check ruleR06LRLR boxR06LRLR = true := by decide +kernel

theorem areaR06LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLR boxR06LRLR).symm.trans geometryR06LRLR) hit

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRL 5 hit with left | right
  · exact areaR06LRLL p w left
  · exact areaR06LRLR p w right

def boxR06LRR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1821652726651777),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 0 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1821652726651777),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (481,1142,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218988230276461),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1218988230276461),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 5, 6, 10, 11]⟩,(.cut 1 7 true (.side 12 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (1,0) (.branch (2,0) (.branch (0,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (2,1) .done .done)) .done)) .done) (.branch (2,0) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218988230276461),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (481,1142,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08LL : Box := [(66026219018932111,68384298269608258),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08LRL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08LRLL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08LRLLL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 12, 1, 3, 6, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done)

theorem geometryR08LRLLL : EfficientHigh.check ruleR08LRLLL boxR08LRLLL = true := by decide +kernel

theorem areaR08LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLL boxR08LRLLL).symm.trans geometryR08LRLLL) hit

def boxR08LRLLR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08LRLLRL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08LRLLRLL : Box := [(68384298269608258,69563337894946331),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08LRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08LRLLRLL : EfficientHigh.check ruleR08LRLLRLL boxR08LRLLRLL = true := by decide +kernel

theorem areaR08LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLRLL boxR08LRLLRLL).symm.trans geometryR08LRLLRLL) hit

def boxR08LRLLRLR : Box := [(69563337894946331,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08LRLLRLRL : Box := [(69563337894946331,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4914811059554710),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08LRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 2, 8, 1, 3, 6, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08LRLLRLRL : EfficientHigh.check ruleR08LRLLRLRL boxR08LRLLRLRL = true := by decide +kernel

theorem areaR08LRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLRLRL boxR08LRLLRLRL).symm.trans geometryR08LRLLRLRL) hit

def boxR08LRLLRLRR : Box := [(69563337894946331,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-4914811059554710,-1218739631577030),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08LRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 3, 5, 6, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LRLLRLRR : EfficientHigh.check ruleR08LRLLRLRR boxR08LRLLRLRR = true := by decide +kernel

theorem areaR08LRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLRLRR boxR08LRLLRLRR).symm.trans geometryR08LRLLRLRR) hit

theorem areaR08LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLLRLR 6 hit with left | right
  · exact areaR08LRLLRLRL p w left
  · exact areaR08LRLLRLRR p w right

theorem areaR08LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLLRL 0 hit with left | right
  · exact areaR08LRLLRLL p w left
  · exact areaR08LRLLRLR p w right

def boxR08LRLLRR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08LRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08LRLLRR : EfficientHigh.check ruleR08LRLLRR boxR08LRLLRR = true := by decide +kernel

theorem areaR08LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLRR boxR08LRLLRR).symm.trans geometryR08LRLLRR) hit

theorem areaR08LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLLR 4 hit with left | right
  · exact areaR08LRLLRL p w left
  · exact areaR08LRLLRR p w right

theorem areaR08LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLL 8 hit with left | right
  · exact areaR08LRLLL p w left
  · exact areaR08LRLLR p w right

def boxR08LRLR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR08LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 1, 3, 5, 6, 10]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08LRLR : EfficientHigh.check ruleR08LRLR boxR08LRLR = true := by decide +kernel

theorem areaR08LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLR boxR08LRLR).symm.trans geometryR08LRLR) hit

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRL 5 hit with left | right
  · exact areaR08LRLL p w left
  · exact areaR08LRLR p w right

def boxR08LRR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218739631577030),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (481,1142,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09LRL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09LRLL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09LRLLL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR09LRLLLL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR09LRLLLLL : Box := [(68384298269608258,69563337894946331),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09LRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09LRLLLLL : EfficientHigh.check ruleR09LRLLLLL boxR09LRLLLLL = true := by decide +kernel

theorem areaR09LRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLLLL boxR09LRLLLLL).symm.trans geometryR09LRLLLLL) hit

def boxR09LRLLLLR : Box := [(69563337894946331,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR09LRLLLLRL : Box := [(69563337894946331,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4914922748825469),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09LRLLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 2, 8, 12, 1, 3, 6, 4, 10]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09LRLLLLRL : EfficientHigh.check ruleR09LRLLLLRL boxR09LRLLLLRL = true := by decide +kernel

theorem areaR09LRLLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLLLRL boxR09LRLLLLRL).symm.trans geometryR09LRLLLLRL) hit

def boxR09LRLLLLRR : Box := [(69563337894946331,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-4914922748825469,-1218963010118548),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09LRLLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 3, 5, 6, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09LRLLLLRR : EfficientHigh.check ruleR09LRLLLLRR boxR09LRLLLLRR = true := by decide +kernel

theorem areaR09LRLLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLLLRR boxR09LRLLLLRR).symm.trans geometryR09LRLLLLRR) hit

theorem areaR09LRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLLLLR 6 hit with left | right
  · exact areaR09LRLLLLRL p w left
  · exact areaR09LRLLLLRR p w right

theorem areaR09LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLLLL 0 hit with left | right
  · exact areaR09LRLLLLL p w left
  · exact areaR09LRLLLLR p w right

def boxR09LRLLLR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09LRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09LRLLLR : EfficientHigh.check ruleR09LRLLLR boxR09LRLLLR = true := by decide +kernel

theorem areaR09LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLLR boxR09LRLLLR).symm.trans geometryR09LRLLLR) hit

theorem areaR09LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLLL 4 hit with left | right
  · exact areaR09LRLLLL p w left
  · exact areaR09LRLLLR p w right

def boxR09LRLLR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR09LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 3, 5, 6, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done))

theorem geometryR09LRLLR : EfficientHigh.check ruleR09LRLLR boxR09LRLLR = true := by decide +kernel

theorem areaR09LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLR boxR09LRLLR).symm.trans geometryR09LRLLR) hit

theorem areaR09LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLL 8 hit with left | right
  · exact areaR09LRLLL p w left
  · exact areaR09LRLLR p w right

def boxR09LRLR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09LRLRL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR09LRLRLL : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 12, 1, 3, 5, 6, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)) .done)

theorem geometryR09LRLRLL : EfficientHigh.check ruleR09LRLRLL boxR09LRLRLL = true := by decide +kernel

theorem areaR09LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLRLL boxR09LRLRLL).symm.trans geometryR09LRLRLL) hit

def boxR09LRLRLR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-3767261088295421,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09LRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09LRLRLR : EfficientHigh.check ruleR09LRLRLR boxR09LRLRLR = true := by decide +kernel

theorem areaR09LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLRLR boxR09LRLRLR).symm.trans geometryR09LRLRLR) hit

theorem areaR09LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLRL 4 hit with left | right
  · exact areaR09LRLRLL p w left
  · exact areaR09LRLRLR p w right

def boxR09LRLRR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR09LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) (.branch (1,0) .done .done) .done)) .done)

theorem geometryR09LRLRR : EfficientHigh.check ruleR09LRLRR boxR09LRLRR = true := by decide +kernel

theorem areaR09LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLRR boxR09LRLRR).symm.trans geometryR09LRLRR) hit

theorem areaR09LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLR 8 hit with left | right
  · exact areaR09LRLRL p w left
  · exact areaR09LRLRR p w right

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRL 5 hit with left | right
  · exact areaR09LRLL p w left
  · exact areaR09LRLR p w right

def boxR09LRR : Box := [(68384298269608258,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1218963010118548),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (481,1142,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4167767284021389,-3095295921430067),(10878787173485113,13579513724361997),(-7204535865846030,-4679319996767327),(-5439393586742557,0),(-8610882487532389,-5862976226959171)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (481,1142,10,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2650175266355515),(10878787173485113,15189091584272928),(-7855449406613202,-3932436549380740),(-5439393586742557,0),(-8610882487532389,-315597129791376)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 1, 5, 6, 4, 10]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) (.branch (1,1) (.branch (2,3) (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done) .done) .done))

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (481,1142,11,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-198165589363705),(-10878787173485114,-5439393586742557),(-8610882487532389,-2082837726033233)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 2, 1, 3, 5, 4, 6, 10]⟩,(.cut 3 6 true (.side 1 true) .terminal (.cut 0 6 true (.side 4 true) (.cut 3 6 true (.side 11 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (481,1148,0,0) = some boxR12 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0481B000
