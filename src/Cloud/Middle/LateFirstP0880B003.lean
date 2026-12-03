import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0880B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨48257497910550528,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨23800096127377408,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (880,10081,16,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(9518938776799473,10198862975142293),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(9518938776799473,10198862975142293),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(9518938776799473,9858900875970883),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LLLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(9518938776799473,9858900875970883),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LLLLL : Box := [(56593902016227524,57772941641565597),(339563412097365133,343100530973379353),(0,7074237752028440),(9518938776799473,9858900875970883),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LLLLL : EfficientHigh.check ruleR01LLLLL boxR01LLLLL = true := by decide +kernel

theorem areaR01LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLL boxR01LLLLL).symm.trans geometryR01LLLLL) hit

def boxR01LLLLR : Box := [(57772941641565597,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(9518938776799473,9858900875970883),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LLLLR : EfficientHigh.check ruleR01LLLLR boxR01LLLLR = true := by decide +kernel

theorem areaR01LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLR boxR01LLLLR).symm.trans geometryR01LLLLR) hit

theorem areaR01LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLLL 0 hit with left | right
  · exact areaR01LLLLL p w left
  · exact areaR01LLLLR p w right

def boxR01LLLR : Box := [(56593902016227524,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(9518938776799473,9858900875970883),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LLLR : EfficientHigh.check ruleR01LLLR boxR01LLLR = true := by decide +kernel

theorem areaR01LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLR boxR01LLLR).symm.trans geometryR01LLLR) hit

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLL 1 hit with left | right
  · exact areaR01LLLL p w left
  · exact areaR01LLLR p w right

def boxR01LLR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(9858900875970883,10198862975142293),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(9518938776799473,10198862975142293),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(10198862975142293,10878787173485113),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (880,10082,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(69563337894946331,70152857707615368),(343100530973379353,346637649849393573),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LL : Box := [(69563337894946331,70152857707615368),(343100530973379353,346637649849393573),(0,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LLL : Box := [(69563337894946331,70152857707615368),(343100530973379353,346637649849393573),(0,3537118876014220),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit

def boxR02LLR : Box := [(69563337894946331,70152857707615368),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(69563337894946331,70152857707615368),(343100530973379353,346637649849393573),(0,7074237752028440),(8499052479285243,8839014578456653),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(69563337894946331,70152857707615368),(343100530973379353,346637649849393573),(0,3537118876014220),(8499052479285243,8839014578456653),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit

def boxR02LRR : Box := [(69563337894946331,70152857707615368),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(8499052479285243,8839014578456653),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RLL : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(8499052479285243,8839014578456653),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RRL : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(8499052479285243,8839014578456653),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(8499052479285243,8839014578456653),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (880,10084,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4845768715539298),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(69563337894946331,70152857707615368),(339563412097365133,343100530973379353),(0,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4845768715539298),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨10318048173618944,[3, 5, 12, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨47884721887344384,[3, 5, 12, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨13854823976964608,[3, 5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4845768715539298),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(8839014578456653,9178976677628063),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4845768715539298),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨10737771689011712,[3, 5, 12, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨47761555346801664,[3, 5, 12, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨13558267002114560,[3, 5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(9178976677628063,9518938776799473),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4845768715539298),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(9178976677628063,9518938776799473),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4845768715539298),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(9178976677628063,9518938776799473),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4845768715539298),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRRL : Box := [(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(9178976677628063,9518938776799473),(-4305441243766195,-4036351166030808),(2719696793371278,4079545190056917),(-6458161865649292,-4845768715539298),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := by decide +kernel

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit

def boxR03RRRR : Box := [(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(9178976677628063,9518938776799473),(-4305441243766195,-4036351166030808),(4079545190056917,5439393586742556),(-6458161865649292,-4845768715539298),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done .done))) .done)

theorem geometryR03RRRR : EfficientHigh.check ruleR03RRRR boxR03RRRR = true := by decide +kernel

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRR boxR03RRRR).symm.trans geometryR03RRRR) hit

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 5 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (880,10085,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,0) .done .done))

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (880,10136,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (880,10282,10,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(10878787173485113,11218749272656522),(-10541477649458229,-9687242798473938),(4419507289228326,4759469388399736),(-12604763267925211,-11839963420357035),(1359848396685639,2719696793371278),(-3229080932824647,-2651173264032940)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨25682308104740608,[2, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3815876472858624,[9, 6, 2, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5371433067184384,[6, 2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨9865559512083968,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10257664478657280,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17064752402403072,[6, 2, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩] (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done)))

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (880,10287,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(11558711371827932,11728692421413637),(-10225422953944712,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-4305441243766195,-3472397090036576)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (880,10293,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(11558711371827932,11884775317513281),(-10070863738188999,-9935323403803655),(4456700221714970,4759469388399736),(-11422665643492407,-11227535119989578),(4079545190056917,4454183249955226),(-3229080932824647,-2904537132157520)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (880,10293,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11558711371827932,11898673470999342),(-10303686868557126,-9687242798473938),(4079545190056917,4759469388399736),(-12502539482719245,-11839963420357035),(1359848396685639,2719696793371278),(-3229080932824647,-2719333983385297)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (880,10296,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(11558711371827932,11728692421413637),(-10763603109415486,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(11558711371827932,11728692421413637),(-10763603109415486,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LL : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(11558711371827932,11728692421413637),(-10763603109415486,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LLL : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(11558711371827932,11728692421413637),(-10763603109415486,-10225422953944712),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit

def boxR10LLR : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(11558711371827932,11728692421413637),(-10225422953944712,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LLRL : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11558711371827932,11728692421413637),(-10225422953944712,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LLRLL : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11558711371827932,11728692421413637),(-10225422953944712,-9687242798473938),(4589488338814031,4674478863606883),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LLRLLL : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11558711371827932,11643701896620784),(-10225422953944712,-9687242798473938),(4589488338814031,4674478863606883),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LLRLLLL : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11558711371827932,11643701896620784),(-10225422953944712,-9687242798473938),(4589488338814031,4674478863606883),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLRLLLL : EfficientHigh.check ruleR10LLRLLLL boxR10LLRLLLL = true := by decide +kernel

theorem areaR10LLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLLLL boxR10LLRLLLL).symm.trans geometryR10LLRLLLL) hit

def boxR10LLRLLLR : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11558711371827932,11643701896620784),(-10225422953944712,-9687242798473938),(4589488338814031,4674478863606883),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLRLLLR : EfficientHigh.check ruleR10LLRLLLR boxR10LLRLLLR = true := by decide +kernel

theorem areaR10LLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLLLR boxR10LLRLLLR).symm.trans geometryR10LLRLLLR) hit

theorem areaR10LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLRLLL 6 hit with left | right
  · exact areaR10LLRLLLL p w left
  · exact areaR10LLRLLLR p w right

def boxR10LLRLLR : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11643701896620784,11728692421413637),(-10225422953944712,-9687242798473938),(4589488338814031,4674478863606883),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LLRLLR : FullHigh.Rule := .corner [⟨⟨13354996905246464,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨13733660302184960,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨12134001559601920,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19508632815604736,[2, 1, 4, 5, 0, 6]⟩,.terminal⟩,⟨⟨13326302455289856,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩] .done

theorem geometryR10LLRLLR : EfficientHigh.check ruleR10LLRLLR boxR10LLRLLR = true := by decide +kernel

theorem areaR10LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLLR boxR10LLRLLR).symm.trans geometryR10LLRLLR) hit

theorem areaR10LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLRLL 3 hit with left | right
  · exact areaR10LLRLLL p w left
  · exact areaR10LLRLLR p w right

def boxR10LLRLR : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11558711371827932,11728692421413637),(-10225422953944712,-9687242798473938),(4674478863606883,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LLRLRL : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11558711371827932,11643701896620784),(-10225422953944712,-9687242798473938),(4674478863606883,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LLRLRLL : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11558711371827932,11643701896620784),(-10225422953944712,-9687242798473938),(4674478863606883,4759469388399736),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLRLRLL : EfficientHigh.check ruleR10LLRLRLL boxR10LLRLRLL = true := by decide +kernel

theorem areaR10LLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLRLL boxR10LLRLRLL).symm.trans geometryR10LLRLRLL) hit

def boxR10LLRLRLR : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11558711371827932,11643701896620784),(-10225422953944712,-9687242798473938),(4674478863606883,4759469388399736),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLRLRLR : EfficientHigh.check ruleR10LLRLRLR boxR10LLRLRLR = true := by decide +kernel

theorem areaR10LLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLRLR boxR10LLRLRLR).symm.trans geometryR10LLRLRLR) hit

theorem areaR10LLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLRLRL 6 hit with left | right
  · exact areaR10LLRLRLL p w left
  · exact areaR10LLRLRLR p w right

def boxR10LLRLRR : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11643701896620784,11728692421413637),(-10225422953944712,-9687242798473938),(4674478863606883,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LLRLRRL : Box := [(74279496396298625,74574256302633143),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11643701896620784,11728692421413637),(-10225422953944712,-9687242798473938),(4674478863606883,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LLRLRRLL : Box := [(74279496396298625,74574256302633143),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11643701896620784,11728692421413637),(-10225422953944712,-9687242798473938),(4674478863606883,4759469388399736),(-11839963420357035,-10763603109415486),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def ruleR10LLRLRRLL : FullHigh.Rule := .corner [⟨⟨23164036237366528,[9, 6, 2, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨31382495774715136,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨17511062025846272,[9, 6, 2, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10LLRLRRLL : EfficientHigh.check ruleR10LLRLRRLL boxR10LLRLRRLL = true := by decide +kernel

theorem areaR10LLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLRRLL boxR10LLRLRRLL).symm.trans geometryR10LLRLRRLL) hit

def boxR10LLRLRRLR : Box := [(74279496396298625,74574256302633143),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11643701896620784,11728692421413637),(-10225422953944712,-9687242798473938),(4674478863606883,4759469388399736),(-11839963420357035,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10LLRLRRLRL : Box := [(74279496396298625,74574256302633143),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11643701896620784,11728692421413637),(-10225422953944712,-9687242798473938),(4674478863606883,4759469388399736),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LLRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLRLRRLRL : EfficientHigh.check ruleR10LLRLRRLRL boxR10LLRLRRLRL = true := by decide +kernel

theorem areaR10LLRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLRRLRL boxR10LLRLRRLRL).symm.trans geometryR10LLRLRRLRL) hit

def boxR10LLRLRRLRR : Box := [(74279496396298625,74574256302633143),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11643701896620784,11728692421413637),(-10225422953944712,-9687242798473938),(4674478863606883,4759469388399736),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LLRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLRLRRLRR : EfficientHigh.check ruleR10LLRLRRLRR boxR10LLRLRRLRR = true := by decide +kernel

theorem areaR10LLRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLRRLRR boxR10LLRLRRLRR).symm.trans geometryR10LLRLRRLRR) hit

theorem areaR10LLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLRLRRLR 6 hit with left | right
  · exact areaR10LLRLRRLRL p w left
  · exact areaR10LLRLRRLRR p w right

theorem areaR10LLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLRLRRL 7 hit with left | right
  · exact areaR10LLRLRRLL p w left
  · exact areaR10LLRLRRLR p w right

def boxR10LLRLRRR : Box := [(74574256302633143,74869016208967662),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(11643701896620784,11728692421413637),(-10225422953944712,-9687242798473938),(4674478863606883,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LLRLRRR : FullHigh.Rule := .corner [⟨⟨6247938218731776,[9, 6, 2, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨28154346605896960,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨33036635256678400,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨4618673956620800,[9, 6, 2, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10LLRLRRR : EfficientHigh.check ruleR10LLRLRRR boxR10LLRLRRR = true := by decide +kernel

theorem areaR10LLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLRRR boxR10LLRLRRR).symm.trans geometryR10LLRLRRR) hit

theorem areaR10LLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLRLRR 0 hit with left | right
  · exact areaR10LLRLRRL p w left
  · exact areaR10LLRLRRR p w right

theorem areaR10LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLRLR 3 hit with left | right
  · exact areaR10LLRLRL p w left
  · exact areaR10LLRLRR p w right

theorem areaR10LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLRL 5 hit with left | right
  · exact areaR10LLRLL p w left
  · exact areaR10LLRLR p w right

def boxR10LLRR : Box := [(74279496396298625,74869016208967662),(348406209287400683,349290489006404238),(8842797190035550,10611356628042660),(11558711371827932,11728692421413637),(-10225422953944712,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLRR : EfficientHigh.check ruleR10LLRR boxR10LLRR = true := by decide +kernel

theorem areaR10LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRR boxR10LLRR).symm.trans geometryR10LLRR) hit

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLR 2 hit with left | right
  · exact areaR10LLRL p w left
  · exact areaR10LLRR p w right

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(74869016208967662,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(11558711371827932,11728692421413637),(-10763603109415486,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨21059574855052544,[9, 6, 2, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨23957905847333632,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨11874276836536576,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨15165836499005184,[9, 6, 2, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(11558711371827932,11728692421413637),(-10763603109415486,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨10770733232253696,[9, 6, 2, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨35818878036550400,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨17650398750703104,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨7817584018420736,[9, 6, 2, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (880,10302,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(12238635570170752,12408616619756456),(-10225422953944712,-9810298434116267),(5269412537156851,5439393586742556),(-11296229786113757,-10763603109415486),(2719696793371278,3431466935471153),(-3229080932824647,-2643739082056047)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (880,10331,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR12RLL : Box := [(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit

def boxR12RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR12RLRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLRL : FullHigh.Rule := .corner [⟨⟨49027108108796928,[2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨23030485929131008,[1, 8, 4, 0, 9, 2, 7]⟩,.terminal⟩] .done

theorem geometryR12RLRL : EfficientHigh.check ruleR12RLRL boxR12RLRL = true := by decide +kernel

theorem areaR12RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRL boxR12RLRL).symm.trans geometryR12RLRL) hit

def boxR12RLRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RLRRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RLRRLL : Box := [(74279496396298625,74869016208967662),(350174768725407793,351059048444411348),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRLL : EfficientHigh.check ruleR12RLRRLL boxR12RLRRLL = true := by decide +kernel

theorem areaR12RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLL boxR12RLRRLL).symm.trans geometryR12RLRRLL) hit

def boxR12RLRRLR : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RLRRLRL : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RLRRLRLL : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RLRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR12RLRRLRLL : EfficientHigh.check ruleR12RLRRLRLL boxR12RLRRLRLL = true := by decide +kernel

theorem areaR12RLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLRLL boxR12RLRRLRLL).symm.trans geometryR12RLRRLRLL) hit

def boxR12RLRRLRLR : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RLRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)

theorem geometryR12RLRRLRLR : EfficientHigh.check ruleR12RLRRLRLR boxR12RLRRLRLR = true := by decide +kernel

theorem areaR12RLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLRLR boxR12RLRRLRLR).symm.trans geometryR12RLRRLRLR) hit

theorem areaR12RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRLRL 2 hit with left | right
  · exact areaR12RLRRLRLL p w left
  · exact areaR12RLRRLRLR p w right

def boxR12RLRRLRR : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(0,2719696793371278),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRLRR : EfficientHigh.check ruleR12RLRRLRR boxR12RLRRLRR = true := by decide +kernel

theorem areaR12RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLRR boxR12RLRRLRR).symm.trans geometryR12RLRRLRR) hit

theorem areaR12RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRLR 4 hit with left | right
  · exact areaR12RLRRLRL p w left
  · exact areaR12RLRRLRR p w right

theorem areaR12RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRL 0 hit with left | right
  · exact areaR12RLRRLL p w left
  · exact areaR12RLRRLR p w right

def boxR12RLRRR : Box := [(74279496396298625,75458536021636699),(351059048444411348,351943328163414903),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRR : EfficientHigh.check ruleR12RLRRR boxR12RLRRR = true := by decide +kernel

theorem areaR12RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRR boxR12RLRRR).symm.trans geometryR12RLRRR) hit

theorem areaR12RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRR 1 hit with left | right
  · exact areaR12RLRRL p w left
  · exact areaR12RLRRR p w right

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLR 8 hit with left | right
  · exact areaR12RLRL p w left
  · exact areaR12RLRR p w right

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 0 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (880,10495,16,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR13RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR13RLL : Box := [(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit

def boxR13RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR13RLRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RLRL : FullHigh.Rule := .corner [⟨⟨48067657664498944,[2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨23989936373428992,[1, 8, 4, 0, 9, 2, 7]⟩,.terminal⟩] .done

theorem geometryR13RLRL : EfficientHigh.check ruleR13RLRL boxR13RLRL = true := by decide +kernel

theorem areaR13RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRL boxR13RLRL).symm.trans geometryR13RLRL) hit

def boxR13RLRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RLRRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RLRRLL : Box := [(74279496396298625,74869016208967662),(350174768725407793,351059048444411348),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRLL : EfficientHigh.check ruleR13RLRRLL boxR13RLRRLL = true := by decide +kernel

theorem areaR13RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRLL boxR13RLRRLL).symm.trans geometryR13RLRRLL) hit

def boxR13RLRRLR : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RLRRLRL : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR13RLRRLRL : EfficientHigh.check ruleR13RLRRLRL boxR13RLRRLRL = true := by decide +kernel

theorem areaR13RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRLRL boxR13RLRRLRL).symm.trans geometryR13RLRRLRL) hit

def boxR13RLRRLRR : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRLRR : EfficientHigh.check ruleR13RLRRLRR boxR13RLRRLRR = true := by decide +kernel

theorem areaR13RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRLRR boxR13RLRRLRR).symm.trans geometryR13RLRRLRR) hit

theorem areaR13RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRLR 4 hit with left | right
  · exact areaR13RLRRLRL p w left
  · exact areaR13RLRRLRR p w right

theorem areaR13RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRL 0 hit with left | right
  · exact areaR13RLRRLL p w left
  · exact areaR13RLRRLR p w right

def boxR13RLRRR : Box := [(74279496396298625,75458536021636699),(351059048444411348,351943328163414903),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRR : EfficientHigh.check ruleR13RLRRR boxR13RLRRR = true := by decide +kernel

theorem areaR13RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRR boxR13RLRRR).symm.trans geometryR13RLRRR) hit

theorem areaR13RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRR 1 hit with left | right
  · exact areaR13RLRRL p w left
  · exact areaR13RLRRR p w right

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLR 8 hit with left | right
  · exact areaR13RLRL p w left
  · exact areaR13RLRR p w right

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 0 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (880,10495,22,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨51566707654935552,[7, 1, 11, 8, 4, 0, 2]⟩,.terminal⟩,⟨⟨20490886382992384,[1, 8, 4, 0, 9, 2, 7]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (880,10495,24,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR15RLL : Box := [(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit

def boxR15RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR15RLRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RLRLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RLRLLL : Box := [(74279496396298625,74869016208967662),(350174768725407793,351059048444411348),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLLL : EfficientHigh.check ruleR15RLRLLL boxR15RLRLLL = true := by decide +kernel

theorem areaR15RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLL boxR15RLRLLL).symm.trans geometryR15RLRLLL) hit

def boxR15RLRLLR : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RLRLLRL : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RLRLLRLL : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(0,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLRLLRLL : EfficientHigh.check ruleR15RLRLLRLL boxR15RLRLLRLL = true := by decide +kernel

theorem areaR15RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLRLL boxR15RLRLLRLL).symm.trans geometryR15RLRLLRLL) hit

def boxR15RLRLLRLR : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR15RLRLLRLR : EfficientHigh.check ruleR15RLRLLRLR boxR15RLRLLRLR = true := by decide +kernel

theorem areaR15RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLRLR boxR15RLRLLRLR).symm.trans geometryR15RLRLLRLR) hit

theorem areaR15RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLLRL 2 hit with left | right
  · exact areaR15RLRLLRLL p w left
  · exact areaR15RLRLLRLR p w right

def boxR15RLRLLRR : Box := [(74869016208967662,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(8159090380113834,10878787173485113),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLLRR : EfficientHigh.check ruleR15RLRLLRR boxR15RLRLLRR = true := by decide +kernel

theorem areaR15RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLRR boxR15RLRLLRR).symm.trans geometryR15RLRLLRR) hit

theorem areaR15RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLLR 4 hit with left | right
  · exact areaR15RLRLLRL p w left
  · exact areaR15RLRLLRR p w right

theorem areaR15RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLL 0 hit with left | right
  · exact areaR15RLRLLL p w left
  · exact areaR15RLRLLR p w right

def boxR15RLRLR : Box := [(74279496396298625,75458536021636699),(351059048444411348,351943328163414903),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLR : EfficientHigh.check ruleR15RLRLR boxR15RLRLR = true := by decide +kernel

theorem areaR15RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLR boxR15RLRLR).symm.trans geometryR15RLRLR) hit

theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRL 1 hit with left | right
  · exact areaR15RLRLL p w left
  · exact areaR15RLRLR p w right

def boxR15RLRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (1,0) .done .done) .done))

theorem geometryR15RLRR : EfficientHigh.check ruleR15RLRR boxR15RLRR = true := by decide +kernel

theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRR boxR15RLRR).symm.trans geometryR15RLRR) hit

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 8 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 0 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (880,10495,31,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0880B003
