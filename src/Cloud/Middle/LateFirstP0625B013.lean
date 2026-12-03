import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0625B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1422408259397412),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1422408259397412),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1422408259397412),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(2719696793371278,5439393586742556),(-4305441243766195,-1422408259397412),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1422408259397412),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RRL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1422408259397412),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1422408259397412),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00RRRL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1422408259397412),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1422408259397412),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 8 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (625,9608,7,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RRL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-4305441243766195,0)]

def boxR01RRLL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RRLL : EfficientHigh.check ruleR01RRLL boxR01RRLL = true := by decide +kernel

theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLL boxR01RRLL).symm.trans geometryR01RRLL) hit

def boxR01RRLR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRLRL : Box := [(57772941641565597,58362461454234633),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRLRL : EfficientHigh.check ruleR01RRLRL boxR01RRLRL = true := by decide +kernel

theorem areaR01RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRL boxR01RRLRL).symm.trans geometryR01RRLRL) hit

def boxR01RRLRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRLRRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3498171010560034),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRLRRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3498171010560034),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RRLRRLL : FullHigh.Rule := .corner [⟨⟨32383780926979328,[8, 5, 12, 0, 2, 7, 1]⟩,.terminal⟩,⟨⟨39673813110948608,[0, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01RRLRRLL : EfficientHigh.check ruleR01RRLRRLL boxR01RRLRRLL = true := by decide +kernel

theorem areaR01RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLL boxR01RRLRRLL).symm.trans geometryR01RRLRRLL) hit

def boxR01RRLRRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3498171010560034),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01RRLRRLR : EfficientHigh.check ruleR01RRLRRLR boxR01RRLRRLR = true := by decide +kernel

theorem areaR01RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLR boxR01RRLRRLR).symm.trans geometryR01RRLRRLR) hit

theorem areaR01RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRL 1 hit with left | right
  · exact areaR01RRLRRLL p w left
  · exact areaR01RRLRRLR p w right

def boxR01RRLRRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3498171010560034,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRLRRRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(6799241983428195,8159090380113834),(-3498171010560034,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRLRRRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(6799241983428195,8159090380113834),(-3498171010560034,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RRLRRRLL : EfficientHigh.check ruleR01RRLRRRLL boxR01RRLRRRLL = true := by decide +kernel

theorem areaR01RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRLL boxR01RRLRRRLL).symm.trans geometryR01RRLRRRLL) hit

def boxR01RRLRRRLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-3498171010560034,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01RRLRRRLR : EfficientHigh.check ruleR01RRLRRRLR boxR01RRLRRRLR = true := by decide +kernel

theorem areaR01RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRLR boxR01RRLRRRLR).symm.trans geometryR01RRLRRRLR) hit

theorem areaR01RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRRL 2 hit with left | right
  · exact areaR01RRLRRRLL p w left
  · exact areaR01RRLRRRLR p w right

def boxR01RRLRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3498171010560034,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRLRRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(6799241983428195,8159090380113834),(-3498171010560034,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RRLRRRRL : EfficientHigh.check ruleR01RRLRRRRL boxR01RRLRRRRL = true := by decide +kernel

theorem areaR01RRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRRL boxR01RRLRRRRL).symm.trans geometryR01RRLRRRRL) hit

def boxR01RRLRRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-3498171010560034,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01RRLRRRRR : EfficientHigh.check ruleR01RRLRRRRR boxR01RRLRRRRR = true := by decide +kernel

theorem areaR01RRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRRR boxR01RRLRRRRR).symm.trans geometryR01RRLRRRRR) hit

theorem areaR01RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRRR 2 hit with left | right
  · exact areaR01RRLRRRRL p w left
  · exact areaR01RRLRRRRR p w right

theorem areaR01RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRR 1 hit with left | right
  · exact areaR01RRLRRRL p w left
  · exact areaR01RRLRRRR p w right

theorem areaR01RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRR 4 hit with left | right
  · exact areaR01RRLRRL p w left
  · exact areaR01RRLRRR p w right

theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLR 0 hit with left | right
  · exact areaR01RRLRL p w left
  · exact areaR01RRLRR p w right

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 8 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right

def boxR01RRR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RRRL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRL : EfficientHigh.check ruleR01RRRL boxR01RRRL = true := by decide +kernel

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRL boxR01RRRL).symm.trans geometryR01RRRL) hit

def boxR01RRRR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(2719696793371278,5439393586742556),(-4305441243766195,-1373019263867876),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 8 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (625,9629,14,0) = some boxR01 := by native_decide

def boxR02 : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8610882487532389,-5239294692130813),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (625,9645,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8610882487532389,-5239337926687236),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (625,9645,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8610882487532389,-5239337926687236),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (625,9645,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR05LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR05LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR05LLLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LLLL : EfficientHigh.check ruleR05LLLL boxR05LLLL = true := by decide +kernel

theorem areaR05LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLL boxR05LLLL).symm.trans geometryR05LLLL) hit

def boxR05LLLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLR : EfficientHigh.check ruleR05LLLR boxR05LLLR = true := by decide +kernel

theorem areaR05LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLR boxR05LLLR).symm.trans geometryR05LLLR) hit

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLL 8 hit with left | right
  · exact areaR05LLLL p w left
  · exact areaR05LLLR p w right

def boxR05LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8499052479285243,8839014578456653),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨3474970723235584,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨58123166383167744,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨8525602384936960,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨1933854546587648,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨3084203006343680,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨651170379457792,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨58107299332559616,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7937089879348992,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨2277831440217856,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨3084203006343680,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨651170379457792,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨58107299332559616,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7937089879348992,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨2277831440217856,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (625,9649,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(2719696793371278,5439393586742556),(-11225407259237639,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (625,9651,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LLLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LLLLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LLLLLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07LLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LLLLLL : EfficientHigh.check ruleR07LLLLLL boxR07LLLLLL = true := by decide +kernel

theorem areaR07LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLLL boxR07LLLLLL).symm.trans geometryR07LLLLLL) hit

def boxR07LLLLLR : Box := [(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07LLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LLLLLR : EfficientHigh.check ruleR07LLLLLR boxR07LLLLLR = true := by decide +kernel

theorem areaR07LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLLR boxR07LLLLLR).symm.trans geometryR07LLLLLR) hit

theorem areaR07LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLLL 0 hit with left | right
  · exact areaR07LLLLLL p w left
  · exact areaR07LLLLLR p w right

def boxR07LLLLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LLLLR : EfficientHigh.check ruleR07LLLLR boxR07LLLLR = true := by decide +kernel

theorem areaR07LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLR boxR07LLLLR).symm.trans geometryR07LLLLR) hit

theorem areaR07LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLL 0 hit with left | right
  · exact areaR07LLLLL p w left
  · exact areaR07LLLLR p w right

def boxR07LLLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LLLR : EfficientHigh.check ruleR07LLLR boxR07LLLR = true := by decide +kernel

theorem areaR07LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLR boxR07LLLR).symm.trans geometryR07LLLR) hit

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLL 5 hit with left | right
  · exact areaR07LLLL p w left
  · exact areaR07LLLR p w right

def boxR07LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-3229080932824647,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (625,9651,14,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7189934835566125,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7295190804329206),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 5]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (625,9699,7,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7189934835566125,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7309966934562623),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (625,9699,8,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-13878646414491647,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨69203589516845312,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2854004521082624,[0, 2, 10, 11]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) (.branch (2,3) .done .done) .done))

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (625,9844,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-13878646414491647,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨69203589516845312,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2854004521082624,[0, 2, 10, 11]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) (.branch (2,3) .done .done) .done))

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (625,9844,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-13868010713611649,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-9976555479688098),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨69203589516845312,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2854004521082624,[0, 2, 10, 11]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) (.branch (2,3) .done .done) .done))

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (625,9844,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-13856677495221364,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨69203589516845312,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2854004521082624,[0, 2, 10, 11]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) (.branch (2,3) .done .done) .done))

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (625,9844,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7480599317244438,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨17067049215755264,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨1852349193025792,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨53138195629146880,[2, 10, 3, 11, 4, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (625,9865,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-7051424287154539,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6870654842143469),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 5]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (625,9904,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0625B013
