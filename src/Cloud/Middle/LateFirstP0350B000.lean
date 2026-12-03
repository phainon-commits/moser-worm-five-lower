import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0350B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8493545342552908),(0,2719696793371278),(0,4211267012390206)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (350,67,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(119819901924981706,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(9687242798473936,9956332876209323),(-1359848396685640,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2462428484513753,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (350,407,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done .done)))

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (350,518,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(0,5439393586742556),(0,1921157058258753),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (350,518,9,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04RL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (350,657,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLL : EfficientHigh.check ruleR05LLLL boxR05LLLL = true := by decide +kernel

theorem areaR05LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLL boxR05LLLL).symm.trans geometryR05LLLL) hit

def boxR05LLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(4305441243766194,4843621399236968),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLLRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(4305441243766194,4843621399236968),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LLLRLL : EfficientHigh.check ruleR05LLLRLL boxR05LLLRLL = true := by decide +kernel

theorem areaR05LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLL boxR05LLLRLL).symm.trans geometryR05LLLRLL) hit

def boxR05LLLRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,4843621399236968),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLLRLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,4843621399236968),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR05LLLRLRL : EfficientHigh.check ruleR05LLLRLRL boxR05LLLRLRL = true := by decide +kernel

theorem areaR05LLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLRL boxR05LLLRLRL).symm.trans geometryR05LLLRLRL) hit

def boxR05LLLRLRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,4843621399236968),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLRLRR : EfficientHigh.check ruleR05LLLRLRR boxR05LLLRLRR = true := by decide +kernel

theorem areaR05LLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLRR boxR05LLLRLRR).symm.trans geometryR05LLLRLRR) hit

theorem areaR05LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRLR 6 hit with left | right
  · exact areaR05LLLRLRL p w left
  · exact areaR05LLLRLRR p w right

theorem areaR05LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRL 3 hit with left | right
  · exact areaR05LLLRLL p w left
  · exact areaR05LLLRLR p w right

def boxR05LLLRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(4843621399236968,5381801554707742),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLLRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(4843621399236968,5381801554707742),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LLLRRL : EfficientHigh.check ruleR05LLLRRL boxR05LLLRRL = true := by decide +kernel

theorem areaR05LLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRRL boxR05LLLRRL).symm.trans geometryR05LLLRRL) hit

def boxR05LLLRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4843621399236968,5381801554707742),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLLRRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4843621399236968,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LLLRRRL : EfficientHigh.check ruleR05LLLRRRL boxR05LLLRRRL = true := by decide +kernel

theorem areaR05LLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRRRL boxR05LLLRRRL).symm.trans geometryR05LLLRRRL) hit

def boxR05LLLRRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4843621399236968,5381801554707742),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLRRRR : EfficientHigh.check ruleR05LLLRRRR boxR05LLLRRRR = true := by decide +kernel

theorem areaR05LLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRRRR boxR05LLLRRRR).symm.trans geometryR05LLLRRRR) hit

theorem areaR05LLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRRR 6 hit with left | right
  · exact areaR05LLLRRRL p w left
  · exact areaR05LLLRRRR p w right

theorem areaR05LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRR 3 hit with left | right
  · exact areaR05LLLRRL p w left
  · exact areaR05LLLRRR p w right

theorem areaR05LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLR 4 hit with left | right
  · exact areaR05LLLRL p w left
  · exact areaR05LLLRR p w right

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLL 5 hit with left | right
  · exact areaR05LLLL p w left
  · exact areaR05LLLR p w right

def boxR05LLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRL : EfficientHigh.check ruleR05LLRL boxR05LLRL = true := by decide +kernel

theorem areaR05LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRL boxR05LLRL).symm.trans geometryR05LLRL) hit

def boxR05LLRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(5381801554707742,5919981710178516),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLRRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(5381801554707742,5919981710178516),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LLRRLL : EfficientHigh.check ruleR05LLRRLL boxR05LLRRLL = true := by decide +kernel

theorem areaR05LLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLL boxR05LLRRLL).symm.trans geometryR05LLRRLL) hit

def boxR05LLRRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(5381801554707742,5919981710178516),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLRRLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(5381801554707742,5919981710178516),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRRLRL : EfficientHigh.check ruleR05LLRRLRL boxR05LLRRLRL = true := by decide +kernel

theorem areaR05LLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLRL boxR05LLRRLRL).symm.trans geometryR05LLRRLRL) hit

def boxR05LLRRLRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(5381801554707742,5919981710178516),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRRLRR : EfficientHigh.check ruleR05LLRRLRR boxR05LLRRLRR = true := by decide +kernel

theorem areaR05LLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLRR boxR05LLRRLRR).symm.trans geometryR05LLRRLRR) hit

theorem areaR05LLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRRLR 6 hit with left | right
  · exact areaR05LLRRLRL p w left
  · exact areaR05LLRRLRR p w right

theorem areaR05LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRRL 3 hit with left | right
  · exact areaR05LLRRLL p w left
  · exact areaR05LLRRLR p w right

def boxR05LLRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(5919981710178516,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLRRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(5919981710178516,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LLRRRL : EfficientHigh.check ruleR05LLRRRL boxR05LLRRRL = true := by decide +kernel

theorem areaR05LLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRRL boxR05LLRRRL).symm.trans geometryR05LLRRRL) hit

def boxR05LLRRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRRRR : EfficientHigh.check ruleR05LLRRRR boxR05LLRRRR = true := by decide +kernel

theorem areaR05LLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRRR boxR05LLRRRR).symm.trans geometryR05LLRRRR) hit

theorem areaR05LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRRR 3 hit with left | right
  · exact areaR05LLRRRL p w left
  · exact areaR05LLRRRR p w right

theorem areaR05LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRR 4 hit with left | right
  · exact areaR05LLRRL p w left
  · exact areaR05LLRRR p w right

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLR 5 hit with left | right
  · exact areaR05LLRL p w left
  · exact areaR05LLRR p w right

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,7534522176590839),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLL : EfficientHigh.check ruleR05LRLL boxR05LRLL = true := by decide +kernel

theorem areaR05LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLL boxR05LRLL).symm.trans geometryR05LRLL) hit

def boxR05LRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6458161865649291,6996342021120065),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRLRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(6458161865649291,6996342021120065),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LRLRLL : EfficientHigh.check ruleR05LRLRLL boxR05LRLRLL = true := by decide +kernel

theorem areaR05LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRLL boxR05LRLRLL).symm.trans geometryR05LRLRLL) hit

def boxR05LRLRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(6458161865649291,6996342021120065),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLRLR : EfficientHigh.check ruleR05LRLRLR boxR05LRLRLR = true := by decide +kernel

theorem areaR05LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRLR boxR05LRLRLR).symm.trans geometryR05LRLRLR) hit

theorem areaR05LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRL 3 hit with left | right
  · exact areaR05LRLRLL p w left
  · exact areaR05LRLRLR p w right

def boxR05LRLRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(6996342021120065,7534522176590839),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLRR : EfficientHigh.check ruleR05LRLRR boxR05LRLRR = true := by decide +kernel

theorem areaR05LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRR boxR05LRLRR).symm.trans geometryR05LRLRR) hit

theorem areaR05LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLR 4 hit with left | right
  · exact areaR05LRLRL p w left
  · exact areaR05LRLRR p w right

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRL 5 hit with left | right
  · exact areaR05LRLL p w left
  · exact areaR05LRLR p w right

def boxR05LRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRRLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRRLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRLLLL : EfficientHigh.check ruleR05LRRLLLL boxR05LRRLLLL = true := by decide +kernel

theorem areaR05LRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRLLLL boxR05LRRLLLL).symm.trans geometryR05LRRLLLL) hit

def boxR05LRRLLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRLLLR : EfficientHigh.check ruleR05LRRLLLR boxR05LRRLLLR = true := by decide +kernel

theorem areaR05LRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRLLLR boxR05LRRLLLR).symm.trans geometryR05LRRLLLR) hit

theorem areaR05LRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRLLL 6 hit with left | right
  · exact areaR05LRRLLLL p w left
  · exact areaR05LRRLLLR p w right

def boxR05LRRLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRLLR : EfficientHigh.check ruleR05LRRLLR boxR05LRRLLR = true := by decide +kernel

theorem areaR05LRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRLLR boxR05LRRLLR).symm.trans geometryR05LRRLLR) hit

theorem areaR05LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRLL 3 hit with left | right
  · exact areaR05LRRLLL p w left
  · exact areaR05LRRLLR p w right

def boxR05LRRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,0) (.branch (1,3) (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done) .done)) .done))

theorem geometryR05LRRLR : EfficientHigh.check ruleR05LRRLR boxR05LRRLR = true := by decide +kernel

theorem areaR05LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRLR boxR05LRRLR).symm.trans geometryR05LRRLR) hit

theorem areaR05LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRL 4 hit with left | right
  · exact areaR05LRRLL p w left
  · exact areaR05LRRLR p w right

def boxR05LRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(7534522176590839,8072702332061613),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRRRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8072702332061613),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRRRLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8072702332061613),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRLLL : EfficientHigh.check ruleR05LRRRLLL boxR05LRRRLLL = true := by decide +kernel

theorem areaR05LRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRLLL boxR05LRRRLLL).symm.trans geometryR05LRRRLLL) hit

def boxR05LRRRLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(7534522176590839,8072702332061613),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LRRRLLR : EfficientHigh.check ruleR05LRRRLLR boxR05LRRRLLR = true := by decide +kernel

theorem areaR05LRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRLLR boxR05LRRRLLR).symm.trans geometryR05LRRRLLR) hit

theorem areaR05LRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRLL 6 hit with left | right
  · exact areaR05LRRRLLL p w left
  · exact areaR05LRRRLLR p w right

def boxR05LRRRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8072702332061613),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRRRLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8072702332061613),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRLRL : EfficientHigh.check ruleR05LRRRLRL boxR05LRRRLRL = true := by decide +kernel

theorem areaR05LRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRLRL boxR05LRRRLRL).symm.trans geometryR05LRRRLRL) hit

def boxR05LRRRLRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8072702332061613),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRLRR : EfficientHigh.check ruleR05LRRRLRR boxR05LRRRLRR = true := by decide +kernel

theorem areaR05LRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRLRR boxR05LRRRLRR).symm.trans geometryR05LRRRLRR) hit

theorem areaR05LRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRLR 6 hit with left | right
  · exact areaR05LRRRLRL p w left
  · exact areaR05LRRRLRR p w right

theorem areaR05LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRL 3 hit with left | right
  · exact areaR05LRRRLL p w left
  · exact areaR05LRRRLR p w right

def boxR05LRRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRRRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRRRRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRRLL : EfficientHigh.check ruleR05LRRRRLL boxR05LRRRRLL = true := by decide +kernel

theorem areaR05LRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRLL boxR05LRRRRLL).symm.trans geometryR05LRRRRLL) hit

def boxR05LRRRRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8072702332061613,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LRRRRLR : EfficientHigh.check ruleR05LRRRRLR boxR05LRRRRLR = true := by decide +kernel

theorem areaR05LRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRLR boxR05LRRRRLR).symm.trans geometryR05LRRRRLR) hit

theorem areaR05LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRL 6 hit with left | right
  · exact areaR05LRRRRLL p w left
  · exact areaR05LRRRRLR p w right

def boxR05LRRRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRRRRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRRRL : EfficientHigh.check ruleR05LRRRRRL boxR05LRRRRRL = true := by decide +kernel

theorem areaR05LRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRRL boxR05LRRRRRL).symm.trans geometryR05LRRRRRL) hit

def boxR05LRRRRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRRRR : EfficientHigh.check ruleR05LRRRRRR boxR05LRRRRRR = true := by decide +kernel

theorem areaR05LRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRRR boxR05LRRRRRR).symm.trans geometryR05LRRRRRR) hit

theorem areaR05LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRR 6 hit with left | right
  · exact areaR05LRRRRRL p w left
  · exact areaR05LRRRRRR p w right

theorem areaR05LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRR 3 hit with left | right
  · exact areaR05LRRRRL p w left
  · exact areaR05LRRRRR p w right

theorem areaR05LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRR 4 hit with left | right
  · exact areaR05LRRRL p w left
  · exact areaR05LRRRR p w right

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRR 5 hit with left | right
  · exact areaR05LRRL p w left
  · exact areaR05LRRR p w right

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 4 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(17685594380071100,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (350,657,12,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,12745316649127772),(0,2719696793371278),(0,4305441243766194)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (350,765,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(8610882487532388,12833896328902657),(0,2719696793371278),(0,4305441243766194)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (350,765,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR08LL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR08LLL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit

def boxR08LLR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR08LLRL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR08LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LLRL : EfficientHigh.check ruleR08LLRL boxR08LLRL = true := by decide +kernel

theorem areaR08LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRL boxR08LLRL).symm.trans geometryR08LLRL) hit

def boxR08LLRR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR08LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08LLRR : EfficientHigh.check ruleR08LLRR boxR08LLRR = true := by decide +kernel

theorem areaR08LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRR boxR08LLRR).symm.trans geometryR08LLRR) hit

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLR 3 hit with left | right
  · exact areaR08LLRL p w left
  · exact areaR08LLRR p w right

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(17685594380071100,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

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

theorem source_R08 : stationaryView.lookup (350,765,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,15327515129394953),(155633230544625685,162707468296654125),(6189958033024885,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(-2719696793371279,0),(4356425594427730,8610882487532388),(0,1359848396685639),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,15327515129394953),(155633230544625685,162707468296654125),(6189958033024885,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(-2719696793371279,0),(4356425594427730,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(14148475504056880,15327515129394953),(155633230544625685,162707468296654125),(6189958033024885,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(-2719696793371279,0),(4356425594427730,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (350,789,0,0) = some boxR09 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0350B000
