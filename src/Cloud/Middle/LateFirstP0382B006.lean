import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0382B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (2,0) .done .done)))) .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(9687242798473936,10225422953944710),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRLLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRLLLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LRLLLLL : EfficientHigh.check ruleR00LRLLLLL boxR00LRLLLLL = true := by decide +kernel

theorem areaR00LRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLLLLL boxR00LRLLLLL).symm.trans geometryR00LRLLLLL) hit

def boxR00LRLLLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRLLLLR : EfficientHigh.check ruleR00LRLLLLR boxR00LRLLLLR = true := by decide +kernel

theorem areaR00LRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLLLLR boxR00LRLLLLR).symm.trans geometryR00LRLLLLR) hit

theorem areaR00LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRLLLL 8 hit with left | right
  · exact areaR00LRLLLLL p w left
  · exact areaR00LRLLLLR p w right

def boxR00LRLLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LRLLLR : EfficientHigh.check ruleR00LRLLLR boxR00LRLLLR = true := by decide +kernel

theorem areaR00LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLLLR boxR00LRLLLR).symm.trans geometryR00LRLLLR) hit

theorem areaR00LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRLLL 6 hit with left | right
  · exact areaR00LRLLLL p w left
  · exact areaR00LRLLLR p w right

def boxR00LRLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LRLLR : EfficientHigh.check ruleR00LRLLR boxR00LRLLR = true := by decide +kernel

theorem areaR00LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLLR boxR00LRLLR).symm.trans geometryR00LRLLR) hit

theorem areaR00LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRLL 3 hit with left | right
  · exact areaR00LRLLL p w left
  · exact areaR00LRLLR p w right

def boxR00LRLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(9687242798473936,10225422953944710),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRLR : EfficientHigh.check ruleR00LRLR boxR00LRLR = true := by decide +kernel

theorem areaR00LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLR boxR00LRLR).symm.trans geometryR00LRLR) hit

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRL 5 hit with left | right
  · exact areaR00LRLL p w left
  · exact areaR00LRLR p w right

def boxR00LRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(10225422953944710,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRRLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRRLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRRLLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LRRLLLL : EfficientHigh.check ruleR00LRRLLLL boxR00LRRLLLL = true := by decide +kernel

theorem areaR00LRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRLLLL boxR00LRRLLLL).symm.trans geometryR00LRRLLLL) hit

def boxR00LRRLLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRRLLLR : EfficientHigh.check ruleR00LRRLLLR boxR00LRRLLLR = true := by decide +kernel

theorem areaR00LRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRLLLR boxR00LRRLLLR).symm.trans geometryR00LRRLLLR) hit

theorem areaR00LRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRLLL 8 hit with left | right
  · exact areaR00LRRLLLL p w left
  · exact areaR00LRRLLLR p w right

def boxR00LRRLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LRRLLR : EfficientHigh.check ruleR00LRRLLR boxR00LRRLLR = true := by decide +kernel

theorem areaR00LRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRLLR boxR00LRRLLR).symm.trans geometryR00LRRLLR) hit

theorem areaR00LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRLL 6 hit with left | right
  · exact areaR00LRRLLL p w left
  · exact areaR00LRRLLR p w right

def boxR00LRRLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LRRLR : EfficientHigh.check ruleR00LRRLR boxR00LRRLR = true := by decide +kernel

theorem areaR00LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRLR boxR00LRRLR).symm.trans geometryR00LRRLR) hit

theorem areaR00LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRL 3 hit with left | right
  · exact areaR00LRRLL p w left
  · exact areaR00LRRLR p w right

def boxR00LRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(10225422953944710,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRRR : EfficientHigh.check ruleR00LRRR boxR00LRRR = true := by decide +kernel

theorem areaR00LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRR boxR00LRRR).symm.trans geometryR00LRRR) hit

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRR 5 hit with left | right
  · exact areaR00LRRL p w left
  · exact areaR00LRRR p w right

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(17685594380071100,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (382,9736,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9149062643003162),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LLLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9149062643003162),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LLLLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9149062643003162),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LLLLL : EfficientHigh.check ruleR01LLLLL boxR01LLLLL = true := by decide +kernel

theorem areaR01LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLL boxR01LLLLL).symm.trans geometryR01LLLLL) hit

def boxR01LLLLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LLLLRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01LLLLRL : EfficientHigh.check ruleR01LLLLRL boxR01LLLLRL = true := by decide +kernel

theorem areaR01LLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLRL boxR01LLLLRL).symm.trans geometryR01LLLLRL) hit

def boxR01LLLLRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LLLLRR : EfficientHigh.check ruleR01LLLLRR boxR01LLLLRR = true := by decide +kernel

theorem areaR01LLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLRR boxR01LLLLRR).symm.trans geometryR01LLLLRR) hit

theorem areaR01LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLLLR 6 hit with left | right
  · exact areaR01LLLLRL p w left
  · exact areaR01LLLLRR p w right

theorem areaR01LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLLL 5 hit with left | right
  · exact areaR01LLLLL p w left
  · exact areaR01LLLLR p w right

def boxR01LLLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 3, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LLLR : EfficientHigh.check ruleR01LLLR boxR01LLLR = true := by decide +kernel

theorem areaR01LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLR boxR01LLLR).symm.trans geometryR01LLLR) hit

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLL 3 hit with left | right
  · exact areaR01LLLL p w left
  · exact areaR01LLLR p w right

def boxR01LLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(9149062643003162,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LLRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(9149062643003162,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LLRL : EfficientHigh.check ruleR01LLRL boxR01LLRL = true := by decide +kernel

theorem areaR01LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRL boxR01LLRL).symm.trans geometryR01LLRL) hit

def boxR01LLRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(9149062643003162,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LLRR : EfficientHigh.check ruleR01LLRR boxR01LLRR = true := by decide +kernel

theorem areaR01LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRR boxR01LLRR).symm.trans geometryR01LLRR) hit

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLR 3 hit with left | right
  · exact areaR01LLRL p w left
  · exact areaR01LLRR p w right

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(9687242798473936,10225422953944710),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LRLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LRLL : EfficientHigh.check ruleR01LRLL boxR01LRLL = true := by decide +kernel

theorem areaR01LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRLL boxR01LRLL).symm.trans geometryR01LRLL) hit

def boxR01LRLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LRLR : EfficientHigh.check ruleR01LRLR boxR01LRLR = true := by decide +kernel

theorem areaR01LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRLR boxR01LRLR).symm.trans geometryR01LRLR) hit

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRL 3 hit with left | right
  · exact areaR01LRLL p w left
  · exact areaR01LRLR p w right

def boxR01LRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(10225422953944710,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LRRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LRRLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LRRLLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01LRRLLL : EfficientHigh.check ruleR01LRRLLL boxR01LRRLLL = true := by decide +kernel

theorem areaR01LRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRLLL boxR01LRRLLL).symm.trans geometryR01LRRLLL) hit

def boxR01LRRLLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 3, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01LRRLLR : EfficientHigh.check ruleR01LRRLLR boxR01LRRLLR = true := by decide +kernel

theorem areaR01LRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRLLR boxR01LRRLLR).symm.trans geometryR01LRRLLR) hit

theorem areaR01LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRRLL 6 hit with left | right
  · exact areaR01LRRLLL p w left
  · exact areaR01LRRLLR p w right

def boxR01LRRLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LRRLR : EfficientHigh.check ruleR01LRRLR boxR01LRRLR = true := by decide +kernel

theorem areaR01LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRLR boxR01LRRLR).symm.trans geometryR01LRRLR) hit

theorem areaR01LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRRL 5 hit with left | right
  · exact areaR01LRRLL p w left
  · exact areaR01LRRLR p w right

def boxR01LRRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(10225422953944710,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LRRR : EfficientHigh.check ruleR01LRRR boxR01LRRR = true := by decide +kernel

theorem areaR01LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRR boxR01LRRR).symm.trans geometryR01LRRR) hit

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRR 3 hit with left | right
  · exact areaR01LRRL p w left
  · exact areaR01LRRR p w right

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(17685594380071100,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (382,9736,8,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLLLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LLLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LLLLLLL : EfficientHigh.check ruleR02LLLLLLL boxR02LLLLLLL = true := by decide +kernel

theorem areaR02LLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLLLL boxR02LLLLLLL).symm.trans geometryR02LLLLLLL) hit

def boxR02LLLLLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02LLLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLLLLLR : EfficientHigh.check ruleR02LLLLLLR boxR02LLLLLLR = true := by decide +kernel

theorem areaR02LLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLLLR boxR02LLLLLLR).symm.trans geometryR02LLLLLLR) hit

theorem areaR02LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLLLL 8 hit with left | right
  · exact areaR02LLLLLLL p w left
  · exact areaR02LLLLLLR p w right

def boxR02LLLLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LLLLLR : EfficientHigh.check ruleR02LLLLLR boxR02LLLLLR = true := by decide +kernel

theorem areaR02LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLLR boxR02LLLLLR).symm.trans geometryR02LLLLLR) hit

theorem areaR02LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLLL 6 hit with left | right
  · exact areaR02LLLLLL p w left
  · exact areaR02LLLLLR p w right

def boxR02LLLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (0,0) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)) .done)

theorem geometryR02LLLLR : EfficientHigh.check ruleR02LLLLR boxR02LLLLR = true := by decide +kernel

theorem areaR02LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLR boxR02LLLLR).symm.trans geometryR02LLLLR) hit

theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLL 3 hit with left | right
  · exact areaR02LLLLL p w left
  · exact areaR02LLLLR p w right

def boxR02LLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02LLLR : EfficientHigh.check ruleR02LLLR boxR02LLLR = true := by decide +kernel

theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLR boxR02LLLR).symm.trans geometryR02LLLR) hit

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 5 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right

def boxR02LLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(9149062643003162,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(9149062643003162,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(9149062643003162,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLRLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(9149062643003162,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLRLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(9149062643003162,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02LLRLLLL : EfficientHigh.check ruleR02LLRLLLL boxR02LLRLLLL = true := by decide +kernel

theorem areaR02LLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRLLLL boxR02LLRLLLL).symm.trans geometryR02LLRLLLL) hit

def boxR02LLRLLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(9149062643003162,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02LLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLRLLLR : EfficientHigh.check ruleR02LLRLLLR boxR02LLRLLLR = true := by decide +kernel

theorem areaR02LLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRLLLR boxR02LLRLLLR).symm.trans geometryR02LLRLLLR) hit

theorem areaR02LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLRLLL 8 hit with left | right
  · exact areaR02LLRLLLL p w left
  · exact areaR02LLRLLLR p w right

def boxR02LLRLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(9149062643003162,9687242798473936),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LLRLLR : EfficientHigh.check ruleR02LLRLLR boxR02LLRLLR = true := by decide +kernel

theorem areaR02LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRLLR boxR02LLRLLR).symm.trans geometryR02LLRLLR) hit

theorem areaR02LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLRLL 6 hit with left | right
  · exact areaR02LLRLLL p w left
  · exact areaR02LLRLLR p w right

def boxR02LLRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,16318180760227669),(9149062643003162,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LLRLR : EfficientHigh.check ruleR02LLRLR boxR02LLRLR = true := by decide +kernel

theorem areaR02LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRLR boxR02LLRLR).symm.trans geometryR02LLRLR) hit

theorem areaR02LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLRL 3 hit with left | right
  · exact areaR02LLRLL p w left
  · exact areaR02LLRLR p w right

def boxR02LLRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(9149062643003162,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(9149062643003162,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LLRRL : EfficientHigh.check ruleR02LLRRL boxR02LLRRL = true := by decide +kernel

theorem areaR02LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRRL boxR02LLRRL).symm.trans geometryR02LLRRL) hit

def boxR02LLRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,16318180760227669),(9149062643003162,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LLRRR : EfficientHigh.check ruleR02LLRRR boxR02LLRRR = true := by decide +kernel

theorem areaR02LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRRR boxR02LLRRR).symm.trans geometryR02LLRRR) hit

theorem areaR02LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLRR 3 hit with left | right
  · exact areaR02LLRRL p w left
  · exact areaR02LLRRR p w right

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLR 5 hit with left | right
  · exact areaR02LLRL p w left
  · exact areaR02LLRR p w right

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 4 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(9687242798473936,10225422953944710),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LRLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LRLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR02LRLLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LRLLLLL : EfficientHigh.check ruleR02LRLLLLL boxR02LRLLLLL = true := by decide +kernel

theorem areaR02LRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLLLLL boxR02LRLLLLL).symm.trans geometryR02LRLLLLL) hit

def boxR02LRLLLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02LRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LRLLLLR : EfficientHigh.check ruleR02LRLLLLR boxR02LRLLLLR = true := by decide +kernel

theorem areaR02LRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLLLLR boxR02LRLLLLR).symm.trans geometryR02LRLLLLR) hit

theorem areaR02LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLLLL 8 hit with left | right
  · exact areaR02LRLLLLL p w left
  · exact areaR02LRLLLLR p w right

def boxR02LRLLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LRLLLR : EfficientHigh.check ruleR02LRLLLR boxR02LRLLLR = true := by decide +kernel

theorem areaR02LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLLLR boxR02LRLLLR).symm.trans geometryR02LRLLLR) hit

theorem areaR02LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLLL 6 hit with left | right
  · exact areaR02LRLLLL p w left
  · exact areaR02LRLLLR p w right

def boxR02LRLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LRLLR : EfficientHigh.check ruleR02LRLLR boxR02LRLLR = true := by decide +kernel

theorem areaR02LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLLR boxR02LRLLR).symm.trans geometryR02LRLLR) hit

theorem areaR02LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLL 3 hit with left | right
  · exact areaR02LRLLL p w left
  · exact areaR02LRLLR p w right

def boxR02LRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(9687242798473936,10225422953944710),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LRLR : EfficientHigh.check ruleR02LRLR boxR02LRLR = true := by decide +kernel

theorem areaR02LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLR boxR02LRLR).symm.trans geometryR02LRLR) hit

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRL 5 hit with left | right
  · exact areaR02LRLL p w left
  · exact areaR02LRLR p w right

def boxR02LRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(10225422953944710,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LRRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR02LRRLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR02LRRLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR02LRRLLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,130873398412526144),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LRRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LRRLLLLL : EfficientHigh.check ruleR02LRRLLLLL boxR02LRRLLLLL = true := by decide +kernel

theorem areaR02LRRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLLLLL boxR02LRRLLLLL).symm.trans geometryR02LRRLLLLL) hit

def boxR02LRRLLLLR : Box := [(16506554754733027,17685594380071100),(130873398412526144,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LRRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done)))

theorem geometryR02LRRLLLLR : EfficientHigh.check ruleR02LRRLLLLR boxR02LRRLLLLR = true := by decide +kernel

theorem areaR02LRRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLLLLR boxR02LRRLLLLR).symm.trans geometryR02LRRLLLLR) hit

theorem areaR02LRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRLLLL 1 hit with left | right
  · exact areaR02LRRLLLLL p w left
  · exact areaR02LRRLLLLR p w right

def boxR02LRRLLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02LRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LRRLLLR : EfficientHigh.check ruleR02LRRLLLR boxR02LRRLLLR = true := by decide +kernel

theorem areaR02LRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLLLR boxR02LRRLLLR).symm.trans geometryR02LRRLLLR) hit

theorem areaR02LRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRLLL 8 hit with left | right
  · exact areaR02LRRLLLL p w left
  · exact areaR02LRRLLLR p w right

def boxR02LRRLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LRRLLR : EfficientHigh.check ruleR02LRRLLR boxR02LRRLLR = true := by decide +kernel

theorem areaR02LRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLLR boxR02LRRLLR).symm.trans geometryR02LRRLLR) hit

theorem areaR02LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRLL 6 hit with left | right
  · exact areaR02LRRLLL p w left
  · exact areaR02LRRLLR p w right

def boxR02LRRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,16318180760227669),(10225422953944710,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LRRLR : EfficientHigh.check ruleR02LRRLR boxR02LRRLR = true := by decide +kernel

theorem areaR02LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLR boxR02LRRLR).symm.trans geometryR02LRRLR) hit

theorem areaR02LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRL 3 hit with left | right
  · exact areaR02LRRLL p w left
  · exact areaR02LRRLR p w right

def boxR02LRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(10225422953944710,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LRRR : EfficientHigh.check ruleR02LRRR boxR02LRRR = true := by decide +kernel

theorem areaR02LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRR boxR02LRRR).symm.trans geometryR02LRRR) hit

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRR 5 hit with left | right
  · exact areaR02LRRL p w left
  · exact areaR02LRRR p w right

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(17685594380071100,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (382,9736,10,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03LL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03LLL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,11301783264886259),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03LLLL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03LLLLL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,13598483966856391),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03LLLLLL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,13598483966856391),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03LLLLLL : EfficientHigh.check ruleR03LLLLLL boxR03LLLLLL = true := by decide +kernel

theorem areaR03LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLLLL boxR03LLLLLL).symm.trans geometryR03LLLLLL) hit

def boxR03LLLLLR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,13598483966856391),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LLLLLR : EfficientHigh.check ruleR03LLLLLR boxR03LLLLLR = true := by decide +kernel

theorem areaR03LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLLLR boxR03LLLLLR).symm.trans geometryR03LLLLLR) hit

theorem areaR03LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLLLL 6 hit with left | right
  · exact areaR03LLLLLL p w left
  · exact areaR03LLLLLR p w right

def boxR03LLLLR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(13598483966856391,16318180760227669),(10763603109415485,11301783264886259),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03LLLLR : EfficientHigh.check ruleR03LLLLR boxR03LLLLR = true := by decide +kernel

theorem areaR03LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLLR boxR03LLLLR).symm.trans geometryR03LLLLR) hit

theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLLL 3 hit with left | right
  · exact areaR03LLLLL p w left
  · exact areaR03LLLLR p w right

def boxR03LLLR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,11301783264886259),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLLR : EfficientHigh.check ruleR03LLLR boxR03LLLR = true := by decide +kernel

theorem areaR03LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLR boxR03LLLR).symm.trans geometryR03LLLR) hit

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLL 5 hit with left | right
  · exact areaR03LLLL p w left
  · exact areaR03LLLR p w right

def boxR03LLR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(11301783264886259,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03LLRL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(11301783264886259,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03LLRLL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,13598483966856391),(11301783264886259,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03LLRLLL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,13598483966856391),(11301783264886259,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LLRLLL : EfficientHigh.check ruleR03LLRLLL boxR03LLRLLL = true := by decide +kernel

theorem areaR03LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRLLL boxR03LLRLLL).symm.trans geometryR03LLRLLL) hit

def boxR03LLRLLR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,13598483966856391),(11301783264886259,11839963420357033),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLRLLR : EfficientHigh.check ruleR03LLRLLR boxR03LLRLLR = true := by decide +kernel

theorem areaR03LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRLLR boxR03LLRLLR).symm.trans geometryR03LLRLLR) hit

theorem areaR03LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLRLL 6 hit with left | right
  · exact areaR03LLRLLL p w left
  · exact areaR03LLRLLR p w right

def boxR03LLRLR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(13598483966856391,16318180760227669),(11301783264886259,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03LLRLR : EfficientHigh.check ruleR03LLRLR boxR03LLRLR = true := by decide +kernel

theorem areaR03LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRLR boxR03LLRLR).symm.trans geometryR03LLRLR) hit

theorem areaR03LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLRL 3 hit with left | right
  · exact areaR03LLRLL p w left
  · exact areaR03LLRLR p w right

def boxR03LLRR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(11301783264886259,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLRR : EfficientHigh.check ruleR03LLRR boxR03LLRR = true := by decide +kernel

theorem areaR03LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRR boxR03LLRR).symm.trans geometryR03LLRR) hit

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLR 5 hit with left | right
  · exact areaR03LLRL p w left
  · exact areaR03LLRR p w right

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(17685594380071100,18864634005409174),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (382,9741,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,14467208519137800),(12916323731298582,14219938561741008),(1849312754699176,5439393586742556),(12916323731298582,15247770965401774),(0,2719696793371278),(1288699629052514,4305441243766194)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 3, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (382,9750,14,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,14467208519137800),(12916323731298582,14219938561741008),(1849312754699176,5439393586742556),(12916323731298582,15247770965401774),(0,2719696793371278),(0,4305441243766194)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (382,9750,15,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(670775495987786,4305441243766194)]

def boxR06L : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(670775495987786,4305441243766194)]

def boxR06LL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,15866193737017244),(12916323731298582,13638402793089493),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(670775495987786,4305441243766194)]

def boxR06LLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,15866193737017244),(12916323731298582,13638402793089493),(451270770725689,2945332178734122),(12916323731298582,16447508288855063),(0,2719696793371278),(670775495987786,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit

def boxR06LLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,15866193737017244),(12916323731298582,13638402793089493),(2945332178734122,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(670775495987786,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,15866193737017244),(13638402793089493,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(670775495987786,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(17685594380071100,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(670775495987786,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (382,9750,16,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(0,4305441243766194)]

def boxR07LL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,13638402793089493),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(0,4305441243766194)]

def boxR07LLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,13638402793089493),(451270770725689,2945332178734122),(12916323731298582,16447508288855063),(0,2719696793371278),(0,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit

def boxR07LLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,13638402793089493),(2945332178734122,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(0,4305441243766194)]

def boxR07LLRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13372490455251178),(12916323731298582,13638402793089493),(2945332178734122,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(0,4305441243766194)]

def boxR07LLRLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13372490455251178),(12916323731298582,13638402793089493),(2945332178734122,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(0,2152720621883097)]

def ruleR07LLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 3, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LLRLL : EfficientHigh.check ruleR07LLRLL boxR07LLRLL = true := by decide +kernel

theorem areaR07LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLL boxR07LLRLL).symm.trans geometryR07LLRLL) hit

def boxR07LLRLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13372490455251178),(12916323731298582,13638402793089493),(2945332178734122,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07LLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLRLR : EfficientHigh.check ruleR07LLRLR boxR07LLRLR = true := by decide +kernel

theorem areaR07LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLR boxR07LLRLR).symm.trans geometryR07LLRLR) hit

theorem areaR07LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLRL 8 hit with left | right
  · exact areaR07LLRLL p w left
  · exact areaR07LLRLR p w right

def boxR07LLRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(13372490455251178,15866193737017244),(12916323731298582,13638402793089493),(2945332178734122,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(0,4305441243766194)]

def ruleR07LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07LLRR : EfficientHigh.check ruleR07LLRR boxR07LLRR = true := by decide +kernel

theorem areaR07LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRR boxR07LLRR).symm.trans geometryR07LLRR) hit

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLR 3 hit with left | right
  · exact areaR07LLRL p w left
  · exact areaR07LLRR p w right

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(13638402793089493,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(17685594380071100,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,15866193737017244),(12916323731298582,14360481854880404),(451270770725689,5439393586742556),(12916323731298582,16447508288855063),(0,2719696793371278),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (382,9750,17,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(17685594380071100,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (382,9750,18,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,10611356628042660),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9069000891419502),(10878787173485113,13598483966856391),(5633773270115509,8610882487532388),(2719696793371278,3399620991714097),(2152720621883097,4305441243766194)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 4 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (382,9776,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12793276742567537),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (382,10000,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(2719696793371278,5439393586742556),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,2690900777353871),(2719696793371278,5439393586742556),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2690900777353871,3229080932824645),(2719696793371278,5439393586742556),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2690900777353871,3229080932824645),(2719696793371278,5439393586742556),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(14148475504056880,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2690900777353871,3229080932824645),(2719696793371278,5439393586742556),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def boxR11RRL : Box := [(14148475504056880,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,6799241983428195),(2690900777353871,3229080932824645),(2719696793371278,5439393586742556),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(14148475504056880,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(6799241983428195,8159090380113834),(2690900777353871,3229080932824645),(2719696793371278,5439393586742556),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (382,10055,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,2690900777353871),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2690900777353871,3229080932824645),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨62324225833891072,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9733368204036864,[2, 10, 11, 6, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (382,10055,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(0,7074237752028440),(4079545190056917,5439393586742556),(4939589864704502,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (382,10105,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5909926793506465),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (382,10132,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(10763603109415485,12423029692305915),(0,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (382,10437,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0382B006
