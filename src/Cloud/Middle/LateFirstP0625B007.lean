import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0625B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5681802538845549),(12238635570170752,13598483966856391),(-11394582637368006,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (625,5420,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-4843621399236970,-4709076360369277),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,11048768223070817),(-4843621399236970,-4709076360369277),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(56593902016227524,57772941641565597),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,11048768223070817),(-4843621399236970,-4709076360369277),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit

def boxR01LR : Box := [(57772941641565597,58951981266903670),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,11048768223070817),(-4843621399236970,-4709076360369277),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(57772941641565597,58362461454234633),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,11048768223070817),(-4843621399236970,-4709076360369277),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit

def boxR01LRR : Box := [(58362461454234633,58951981266903670),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,11048768223070817),(-4843621399236970,-4709076360369277),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LRRL : Box := [(58362461454234633,58951981266903670),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(10878787173485113,11048768223070817),(-4843621399236970,-4709076360369277),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01LRRL : EfficientHigh.check ruleR01LRRL boxR01LRRL = true := by decide +kernel

theorem areaR01LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRL boxR01LRRL).symm.trans geometryR01LRRL) hit

def boxR01LRRR : Box := [(58362461454234633,58951981266903670),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(10878787173485113,11048768223070817),(-4843621399236970,-4709076360369277),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LRRR : EfficientHigh.check ruleR01LRRR boxR01LRRR = true := by decide +kernel

theorem areaR01LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRR boxR01LRRR).symm.trans geometryR01LRRR) hit

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRR 2 hit with left | right
  · exact areaR01LRRL p w left
  · exact areaR01LRRR p w right

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 0 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(11048768223070817,11218749272656522),(-4843621399236970,-4709076360369277),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(56593902016227524,57772941641565597),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(11048768223070817,11218749272656522),(-4843621399236970,-4709076360369277),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(57772941641565597,58951981266903670),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(11048768223070817,11218749272656522),(-4843621399236970,-4709076360369277),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (625,5573,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,57772941641565597),(328952055469322472,332489174345336692),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(57772941641565597,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(57772941641565597,58362461454234633),(328952055469322472,332489174345336692),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RRL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (625,5804,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨11293269365454336,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨17525501383760640,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨43238823288712960,[2, 10, 1, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (625,5808,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,57772941641565597),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(57772941641565597,58362461454234633),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (625,5815,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6647669735089339),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (625,5844,11,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6838827002856916),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (625,5844,15,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨8690580867590912,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨59485435326608384,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3881577843728640,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6727251943384680,-6458161865649292),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6727251943384680,-6458161865649292),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨8690580867590912,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨59485435326608384,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3881577843728640,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6727251943384680,-6458161865649292),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6727251943384680,-6592706904516986),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07RRLL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6727251943384680,-6592706904516986),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def ruleR07RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRLL : EfficientHigh.check ruleR07RRLL boxR07RRLL = true := by decide +kernel

theorem areaR07RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLL boxR07RRLL).symm.trans geometryR07RRLL) hit

def boxR07RRLR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6727251943384680,-6592706904516986),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07RRLRL : Box := [(61310060517579817,63668139768255964),(335142013502347357,335584153361849134),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6727251943384680,-6592706904516986),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07RRLRL : FullHigh.Rule := .corner [⟨⟨8690580867590912,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨59485435326608384,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3881577843728640,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07RRLRL : EfficientHigh.check ruleR07RRLRL boxR07RRLRL = true := by decide +kernel

theorem areaR07RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRL boxR07RRLRL).symm.trans geometryR07RRLRL) hit

def boxR07RRLRR : Box := [(61310060517579817,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6727251943384680,-6592706904516986),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLRR : EfficientHigh.check ruleR07RRLRR boxR07RRLRR = true := by decide +kernel

theorem areaR07RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRR boxR07RRLRR).symm.trans geometryR07RRLRR) hit

theorem areaR07RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLR 1 hit with left | right
  · exact areaR07RRLRL p w left
  · exact areaR07RRLRR p w right

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRL 7 hit with left | right
  · exact areaR07RRLL p w left
  · exact areaR07RRLR p w right

def boxR07RRR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6592706904516986,-6458161865649292),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR07RRRL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6592706904516986,-6458161865649292),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def ruleR07RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRRL : EfficientHigh.check ruleR07RRRL boxR07RRRL = true := by decide +kernel

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRL boxR07RRRL).symm.trans geometryR07RRRL) hit

def boxR07RRRR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6592706904516986,-6458161865649292),(4759469388399736,5439393586742556),(-7534522176590841,-6996342021120067),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRR : EfficientHigh.check ruleR07RRRR boxR07RRRR = true := by decide +kernel

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRR boxR07RRRR).symm.trans geometryR07RRRR) hit

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 7 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (625,5846,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(12238635570170752,13598483966856391),(-6990243786936636,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 5]⟩,.terminal⟩] (.branch (2,0) (.branch (1,1) (.branch (2,1) .done .done) .done) .done)

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (625,5863,8,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,17678029156913308),(-7469389317339957,-6458161865649292),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (625,5866,12,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(12238635570170752,13598483966856391),(-8242357613768274,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (625,5877,12,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨40649880657620480,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14256714539729408,[8, 5, 0, 6, 2, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17150998840578048,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (625,5892,11,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨6730966623422976,[2, 3, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨65326627414504960,[2, 3, 11, 4, 12, 0]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (625,5895,20,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨7862700927928064,[5, 12, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4654033116867584,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15559548306165248,[5, 0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11570949903771392,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5774866493053184,[5, 0, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11161695549194752,[8, 4, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨7642348288472576,[0, 2, 10, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7831451452475136,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (625,5895,30,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,66320978925266629),(339121272237863355,339563412097365133),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-8072702332061615,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (625,5919,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7205621053212241,-6458161865649292),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7205621053212241,-6458161865649292),(5439393586742556,6799241983428195),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7205621053212241,-6458161865649292),(5439393586742556,6799241983428195),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨45388892632663040,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26668701405264896,[5, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (625,5938,10,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0625B007
