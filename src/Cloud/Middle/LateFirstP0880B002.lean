import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0880B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,0)]

def boxR00LL : Box := [(63668139768255964,64847179393594037),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨57481759326547968,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14575834711379968,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,0)]

def boxR00LRL : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR00LRLL : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR00LRLL : FullHigh.Rule := .corner [⟨⟨57481759326547968,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14575834711379968,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LRLL : EfficientHigh.check ruleR00LRLL boxR00LRLL = true := by decide +kernel

theorem areaR00LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLL boxR00LRLL).symm.trans geometryR00LRLL) hit

def boxR00LRLR : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]

def boxR00LRLRL : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3059658892542687),(-1076360310941549,-538180155470775)]

def boxR00LRLRLL : Box := [(64847179393594037,65436699206263074),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3059658892542687),(-1076360310941549,-538180155470775)]

def ruleR00LRLRLL : FullHigh.Rule := .corner [⟨⟨57481759326547968,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14575834711379968,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LRLRLL : EfficientHigh.check ruleR00LRLRLL boxR00LRLRLL = true := by decide +kernel

theorem areaR00LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLRLL boxR00LRLRLL).symm.trans geometryR00LRLRLL) hit

def boxR00LRLRLR : Box := [(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3059658892542687),(-1076360310941549,-538180155470775)]

def boxR00LRLRLRL : Box := [(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3059658892542687),(-1076360310941549,-538180155470775)]

def boxR00LRLRLRLL : Box := [(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,3059658892542687),(-1076360310941549,-538180155470775)]

def ruleR00LRLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LRLRLRLL : EfficientHigh.check ruleR00LRLRLRLL boxR00LRLRLRLL = true := by decide +kernel

theorem areaR00LRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLRLRLL boxR00LRLRLRLL).symm.trans geometryR00LRLRLRLL) hit

def boxR00LRLRLRLR : Box := [(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3059658892542687),(-1076360310941549,-538180155470775)]

def ruleR00LRLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LRLRLRLR : EfficientHigh.check ruleR00LRLRLRLR boxR00LRLRLRLR = true := by decide +kernel

theorem areaR00LRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLRLRLR boxR00LRLRLRLR).symm.trans geometryR00LRLRLRLR) hit

theorem areaR00LRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRLRLRL 5 hit with left | right
  · exact areaR00LRLRLRLL p w left
  · exact areaR00LRLRLRLR p w right

def boxR00LRLRLRR : Box := [(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(7958517471031995,8842797190035550),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3059658892542687),(-1076360310941549,-538180155470775)]

def ruleR00LRLRLRR : FullHigh.Rule := .corner [⟨⟨57481759326547968,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14575834711379968,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LRLRLRR : EfficientHigh.check ruleR00LRLRLRR boxR00LRLRLRR = true := by decide +kernel

theorem areaR00LRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLRLRR boxR00LRLRLRR).symm.trans geometryR00LRLRLRR) hit

theorem areaR00LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRLRLR 2 hit with left | right
  · exact areaR00LRLRLRL p w left
  · exact areaR00LRLRLRR p w right

theorem areaR00LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRLRL 0 hit with left | right
  · exact areaR00LRLRLL p w left
  · exact areaR00LRLRLR p w right

def boxR00LRLRR : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(3059658892542687,3399620991714097),(-1076360310941549,-538180155470775)]

def ruleR00LRLRR : FullHigh.Rule := .corner [⟨⟨57481759326547968,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14575834711379968,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LRLRR : EfficientHigh.check ruleR00LRLRR boxR00LRLRR = true := by decide +kernel

theorem areaR00LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLRR boxR00LRLRR).symm.trans geometryR00LRLRR) hit

theorem areaR00LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRLR 7 hit with left | right
  · exact areaR00LRLRL p w left
  · exact areaR00LRLRR p w right

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRL 3 hit with left | right
  · exact areaR00LRLL p w left
  · exact areaR00LRLR p w right

def boxR00LRR : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-538180155470775,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨57481759326547968,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14575834711379968,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(3399620991714097,4079545190056917),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨57481759326547968,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨14575834711379968,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (880,9297,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(60131020892241743,61310060517579817),(339563412097365133,343100530973379353),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(60131020892241743,61310060517579817),(339563412097365133,341331971535372243),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(60131020892241743,61310060517579817),(339563412097365133,340447691816368688),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(60131020892241743,61310060517579817),(339563412097365133,340447691816368688),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit

def boxR01LLR : Box := [(60131020892241743,61310060517579817),(339563412097365133,340447691816368688),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(60131020892241743,61310060517579817),(340447691816368688,341331971535372243),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨31869051125841408,[2, 1, 8, 4, 5, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8319491786244608,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31869051125841920,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(60131020892241743,61310060517579817),(341331971535372243,343100530973379353),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨31869051125841408,[2, 1, 8, 4, 5, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8319491786244608,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31869051125841920,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (880,9333,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 3, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨5666753840700160,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨34619267793030656,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨31771572404197120,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (880,9445,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,-807270233206162)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,-807270233206162)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,-807270233206162)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (880,9493,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7800298685864393,-6458161865649292),(5439393586742556,6799241983428195),(-6458161865649292,-4815959930037688),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (880,9493,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,69563337894946331),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (880,9578,16,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,69563337894946331),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (880,9578,17,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-5650891632443131,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-5650891632443131,-5516346593575438),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨2836510455802880,[2, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨47252105111070720,[0, 2, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨21881485277756160,[0, 2, 1, 3, 8, 4]⟩,.terminal⟩,⟨⟨87493193298176,[4, 0, 6, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-5516346593575438,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5516346593575438,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,16658142859399078),(-5516346593575438,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit

def boxR07RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16658142859399078,16998104958570488),(-5516346593575438,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07RLRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(16658142859399078,16998104958570488),(-5516346593575438,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR07RLRL : FullHigh.Rule := .corner [⟨⟨19241515242073344,[2, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨12252323018431488,[0, 2, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨16005468855692032,[4, 0, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨24558286921731072,[0, 2, 7, 1, 3, 8, 4, 5]⟩,.terminal⟩] .done

theorem geometryR07RLRL : EfficientHigh.check ruleR07RLRL boxR07RLRL = true := by decide +kernel

theorem areaR07RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRL boxR07RLRL).symm.trans geometryR07RLRL) hit

def boxR07RLRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(16658142859399078,16998104958570488),(-5516346593575438,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR07RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRR : EfficientHigh.check ruleR07RLRR boxR07RLRR = true := by decide +kernel

theorem areaR07RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRR boxR07RLRR).symm.trans geometryR07RLRR) hit

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLR 1 hit with left | right
  · exact areaR07RLRL p w left
  · exact areaR07RLRR p w right

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-5516346593575438,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (880,10034,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6189071787913905),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-6458161865649292,-6189071787913905),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨2836510455802880,[2, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨47252105111070720,[0, 2, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨21881485277756160,[0, 2, 1, 3, 8, 4]⟩,.terminal⟩,⟨⟨87493193298176,[4, 0, 6, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-5650891632443131,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6189071787913905),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 5]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-6189071787913905,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨2836510455802880,[2, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨47252105111070720,[0, 2, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨21881485277756160,[0, 2, 1, 3, 8, 4]⟩,.terminal⟩,⟨⟨87493193298176,[4, 0, 6, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (880,10034,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6189071787913905),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-5919981710178518,-5650891632443131),(9518938776799473,10878787173485113),(-6458161865649292,-6189071787913905),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨2836510455802880,[2, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨47252105111070720,[0, 2, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨21881485277756160,[0, 2, 1, 3, 8, 4]⟩,.terminal⟩,⟨⟨87493193298176,[4, 0, 6, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-5650891632443131,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6189071787913905),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR09LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-5650891632443131,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR09LRLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-5650891632443131,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR09LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR09LRLL : EfficientHigh.check ruleR09LRLL boxR09LRLL = true := by decide +kernel

theorem areaR09LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLL boxR09LRLL).symm.trans geometryR09LRLL) hit

def boxR09LRLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-5650891632443131,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-6323616826781599),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR09LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LRLR : EfficientHigh.check ruleR09LRLR boxR09LRLR = true := by decide +kernel

theorem areaR09LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLR boxR09LRLR).symm.trans geometryR09LRLR) hit

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRL 0 hit with left | right
  · exact areaR09LRLL p w left
  · exact areaR09LRLR p w right

def boxR09LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-5650891632443131,-5381801554707744),(9518938776799473,10878787173485113),(-6323616826781599,-6189071787913905),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨2836510455802880,[2, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨47252105111070720,[0, 2, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨21881485277756160,[0, 2, 1, 3, 8, 4]⟩,.terminal⟩,⟨⟨87493193298176,[4, 0, 6, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-6189071787913905,-5919981710178518),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨2836510455802880,[2, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨47252105111070720,[0, 2, 1, 3, 8, 5]⟩,.terminal⟩,⟨⟨21881485277756160,[0, 2, 1, 3, 8, 4]⟩,.terminal⟩,⟨⟨87493193298176,[4, 0, 6, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (880,10034,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨46568246198939648,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨20645657934743040,[4, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨3460096325678080,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨1383593578567168,[4, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (880,10071,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (880,10076,8,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (880,10076,9,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(339563412097365133,343100530973379353),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(56593902016227524,61310060517579817),(339563412097365133,343100530973379353),(0,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LLL : Box := [(56593902016227524,61310060517579817),(339563412097365133,341331971535372243),(0,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LLLL : Box := [(56593902016227524,61310060517579817),(339563412097365133,341331971535372243),(0,3537118876014220),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LLLL : EfficientHigh.check ruleR13LLLL boxR13LLLL = true := by decide +kernel

theorem areaR13LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLL boxR13LLLL).symm.trans geometryR13LLLL) hit

def boxR13LLLR : Box := [(56593902016227524,61310060517579817),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LLLRL : Box := [(56593902016227524,58951981266903670),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LLLRL : FullHigh.Rule := .corner [⟨⟨40390595441063424,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨17077348401716224,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨14589650195148288,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR13LLLRL : EfficientHigh.check ruleR13LLLRL boxR13LLLRL = true := by decide +kernel

theorem areaR13LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLRL boxR13LLLRL).symm.trans geometryR13LLLRL) hit

def boxR13LLLRR : Box := [(58951981266903670,61310060517579817),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR13LLLRR : EfficientHigh.check ruleR13LLLRR boxR13LLLRR = true := by decide +kernel

theorem areaR13LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLRR boxR13LLLRR).symm.trans geometryR13LLLRR) hit

theorem areaR13LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLLR 0 hit with left | right
  · exact areaR13LLLRL p w left
  · exact areaR13LLLRR p w right

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLL 2 hit with left | right
  · exact areaR13LLLL p w left
  · exact areaR13LLLR p w right

def boxR13LLR : Box := [(56593902016227524,61310060517579817),(341331971535372243,343100530973379353),(0,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨40479472980622848,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨16648463337208064,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨14929657720097024,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,61310060517579817),(339563412097365133,343100530973379353),(0,7074237752028440),(8499052479285243,8839014578456653),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨55946733602215168,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨9047906328679936,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨3935814742992896,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨3127139364039936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) (.branch (1,3) (.branch (0,0) (.branch (0,2) (.branch (0,3) .done .done) .done) .done) .done) .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,61310060517579817),(343100530973379353,346637649849393573),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨55946733602215168,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨9047906328679936,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨3935814742992896,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨3127139364039936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (880,10080,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨38620169120019200,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨18173917180275456,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15263507737633280,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (880,10080,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨69839303418941440,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1076887587672064,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨1141403031314432,[1, 4, 0, 9, 2, 7]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit

def boxR15LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (880,10081,13,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0880B002
