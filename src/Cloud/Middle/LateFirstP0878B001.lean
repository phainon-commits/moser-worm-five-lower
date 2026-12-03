import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0878B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRL : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLL : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLLL : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(10611356628042660,12379916066049770),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLL : EfficientHigh.check ruleR00RRLLL boxR00RRLLL = true := by decide +kernel

theorem areaR00RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLL boxR00RRLLL).symm.trans geometryR00RRLLL) hit

def boxR00RRLLR : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRLLRL : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done (.branch (1,0) .done .done))) .done)

theorem geometryR00RRLLRL : EfficientHigh.check ruleR00RRLLRL boxR00RRLLRL = true := by decide +kernel

theorem areaR00RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRL boxR00RRLLRL).symm.trans geometryR00RRLLRL) hit

def boxR00RRLLRR : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RRLLRRL : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def boxR00RRLLRRLL : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def boxR00RRLLRRLLL : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR00RRLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLRRLLL : EfficientHigh.check ruleR00RRLLRRLLL boxR00RRLLRRLLL = true := by decide +kernel

theorem areaR00RRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRLLL boxR00RRLLRRLLL).symm.trans geometryR00RRLLRRLLL) hit

def boxR00RRLLRRLLR : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(12379916066049770,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR00RRLLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLRRLLR : EfficientHigh.check ruleR00RRLLRRLLR boxR00RRLLRRLLR = true := by decide +kernel

theorem areaR00RRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRLLR boxR00RRLLRRLLR).symm.trans geometryR00RRLLRRLLR) hit

theorem areaR00RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRRLL 4 hit with left | right
  · exact areaR00RRLLRRLLL p w left
  · exact areaR00RRLLRRLLR p w right

def boxR00RRLLRRLR : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(12379916066049770,14148475504056880),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR00RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLRRLR : EfficientHigh.check ruleR00RRLLRRLR boxR00RRLLRRLR = true := by decide +kernel

theorem areaR00RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRLR boxR00RRLLRRLR).symm.trans geometryR00RRLLRRLR) hit

theorem areaR00RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRRL 4 hit with left | right
  · exact areaR00RRLLRRLL p w left
  · exact areaR00RRLLRRLR p w right

def boxR00RRLLRRR : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR00RRLLRRRL : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR00RRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLRRRL : EfficientHigh.check ruleR00RRLLRRRL boxR00RRLLRRRL = true := by decide +kernel

theorem areaR00RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRRL boxR00RRLLRRRL).symm.trans geometryR00RRLLRRRL) hit

def boxR00RRLLRRRR : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(12379916066049770,14148475504056880),(0,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR00RRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLLRRRR : EfficientHigh.check ruleR00RRLLRRRR boxR00RRLLRRRR = true := by decide +kernel

theorem areaR00RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLLRRRR boxR00RRLLRRRR).symm.trans geometryR00RRLLRRRR) hit

theorem areaR00RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRRR 4 hit with left | right
  · exact areaR00RRLLRRRL p w left
  · exact areaR00RRLLRRRR p w right

theorem areaR00RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLRR 8 hit with left | right
  · exact areaR00RRLLRRL p w left
  · exact areaR00RRLLRRR p w right

theorem areaR00RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLLR 8 hit with left | right
  · exact areaR00RRLLRL p w left
  · exact areaR00RRLLRR p w right

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRLL 2 hit with left | right
  · exact areaR00RRLLL p w left
  · exact areaR00RRLLR p w right

def boxR00RRLR : Box := [(14148475504056880,16506554754733027),(382008838609535774,396157314113592655),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLR : EfficientHigh.check ruleR00RRLR boxR00RRLR = true := by decide +kernel

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLR boxR00RRLR).symm.trans geometryR00RRLR) hit

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 5 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(16506554754733027,18864634005409174),(382008838609535774,396157314113592655),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 0 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : stationaryView.lookup (878,1222,16,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,12969435878718806),(374934600857507334,382008838609535774),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,5381801554707742),(0,2719696793371278),(5538789831958474,8610882487532388),(-1359848396685640,0),(538180155470774,1076360310941548)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 1, 4, 5, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (878,1274,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,7984986622839245),(0,2719696793371278),(7133217582722930,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4, 8, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (878,1274,10,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4372049121967033,7627246609174786),(0,2719696793371278),(7586054885543004,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (878,1274,12,0) = some boxR03 := by native_decide

def boxR04 : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,7964924347507205),(5439393586742556,8159090380113834),(6288369674513960,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR04L : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,7964924347507205),(5439393586742556,8159090380113834),(6288369674513960,8610882487532388),(-1359848396685640,0),(0,538180155470774)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨1748917247006976,[1, 4, 12, 0, 9, 2, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨70308676790920960,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,7964924347507205),(5439393586742556,8159090380113834),(6288369674513960,8610882487532388),(-1359848396685640,0),(538180155470774,1076360310941548)]

def boxR04RL : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6135182795636699),(5439393586742556,8159090380113834),(6288369674513960,8610882487532388),(-1359848396685640,0),(538180155470774,1076360310941548)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(6135182795636699,7964924347507205),(5439393586742556,8159090380113834),(6288369674513960,8610882487532388),(-1359848396685640,0),(538180155470774,1076360310941548)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨1748917247006976,[1, 4, 12, 0, 9, 2, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨70308676790920960,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (878,1274,14,0) = some boxR04 := by native_decide

def boxR05 : Box := [(11790396253380733,12379916066049769),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(5633008018466826,6458161865649291),(263500209877894,2719696793371278),(8693781867169262,10070312497594608),(-339962099171410,0),(1076360310941548,2152720621883097)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 1, 11, 4, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (878,1319,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(11790396253380733,12969435878718806),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR06LL : Box := [(11790396253380733,12969435878718806),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,-339962099171410),(1076360310941548,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨57071442694482176,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨6414212544501504,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8571938798944256,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(11790396253380733,12969435878718806),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-339962099171410,0),(1076360310941548,2152720621883097)]

def boxR06LRL : Box := [(11790396253380733,12379916066049769),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-339962099171410,0),(1076360310941548,2152720621883097)]

def boxR06LRLL : Box := [(11790396253380733,12379916066049769),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-339962099171410,0),(1076360310941548,2152720621883097)]

def boxR06LRLLL : Box := [(11790396253380733,12379916066049769),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(14958332363542030,15638256561884849),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-339962099171410,0),(1076360310941548,2152720621883097)]

def ruleR06LRLLL : FullHigh.Rule := .corner [⟨⟨53155755713433856,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨18901838324494080,[3, 1, 8, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR06LRLLL : EfficientHigh.check ruleR06LRLLL boxR06LRLLL = true := by decide +kernel

theorem areaR06LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLLL boxR06LRLLL).symm.trans geometryR06LRLLL) hit

def boxR06LRLLR : Box := [(11790396253380733,12379916066049769),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(15638256561884849,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-339962099171410,0),(1076360310941548,2152720621883097)]

def ruleR06LRLLR : FullHigh.Rule := .corner [⟨⟨57071442694482176,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨6414212544501504,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8571938798944256,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06LRLLR : EfficientHigh.check ruleR06LRLLR boxR06LRLLR = true := by decide +kernel

theorem areaR06LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLLR boxR06LRLLR).symm.trans geometryR06LRLLR) hit

theorem areaR06LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLL 3 hit with left | right
  · exact areaR06LRLLL p w left
  · exact areaR06LRLLR p w right

def boxR06LRLR : Box := [(11790396253380733,12379916066049769),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-339962099171410,0),(1076360310941548,2152720621883097)]

def boxR06LRLRL : Box := [(11790396253380733,12379916066049769),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(14958332363542030,15638256561884849),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-339962099171410,0),(1076360310941548,2152720621883097)]

def boxR06LRLRLL : Box := [(11790396253380733,12379916066049769),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-339962099171410,0),(1076360310941548,2152720621883097)]

def ruleR06LRLRLL : FullHigh.Rule := .corner [⟨⟨57071442694482176,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨6414212544501504,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8571938798944256,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06LRLRLL : EfficientHigh.check ruleR06LRLRLL boxR06LRLRLL = true := by decide +kernel

theorem areaR06LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRLL boxR06LRLRLL).symm.trans geometryR06LRLRLL) hit

def boxR06LRLRLR : Box := [(11790396253380733,12379916066049769),(385545957485549994,389083076361564214),(10611356628042660,14148475504056880),(14958332363542030,15638256561884849),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-339962099171410,0),(1076360310941548,2152720621883097)]

def ruleR06LRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LRLRLR : EfficientHigh.check ruleR06LRLRLR boxR06LRLRLR = true := by decide +kernel

theorem areaR06LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRLR boxR06LRLRLR).symm.trans geometryR06LRLRLR) hit

theorem areaR06LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLRL 2 hit with left | right
  · exact areaR06LRLRLL p w left
  · exact areaR06LRLRLR p w right

def boxR06LRLRR : Box := [(11790396253380733,12379916066049769),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(15638256561884849,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-339962099171410,0),(1076360310941548,2152720621883097)]

def ruleR06LRLRR : FullHigh.Rule := .corner [⟨⟨57071442694482176,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨6414212544501504,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8571938798944256,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06LRLRR : EfficientHigh.check ruleR06LRLRR boxR06LRLRR = true := by decide +kernel

theorem areaR06LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRR boxR06LRLRR).symm.trans geometryR06LRLRR) hit

theorem areaR06LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLR 3 hit with left | right
  · exact areaR06LRLRL p w left
  · exact areaR06LRLRR p w right

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRL 1 hit with left | right
  · exact areaR06LRLL p w left
  · exact areaR06LRLR p w right

def boxR06LRR : Box := [(12379916066049769,12969435878718806),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-339962099171410,0),(1076360310941548,2152720621883097)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨57071442694482176,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨6414212544501504,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8571938798944256,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 0 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(12969435878718806,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨57071442694482176,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨6414212544501504,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8571938798944256,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (878,1319,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(11790396253380733,12969435878718806),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨56621074377267712,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨4177648626129664,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨11258871034530560,[3, 1, 8, 0, 9, 2]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,3) .done .done)) .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(12969435878718806,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨57071442694482176,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨6414212544501504,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8571938798944256,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (878,1319,8,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LL : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LLL : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LLLL : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08LLLL : EfficientHigh.check ruleR08LLLL boxR08LLLL = true := by decide +kernel

theorem areaR08LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLL boxR08LLLL).symm.trans geometryR08LLLL) hit

def boxR08LLLR : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08LLLR : EfficientHigh.check ruleR08LLLR boxR08LLLR = true := by decide +kernel

theorem areaR08LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLR boxR08LLLR).symm.trans geometryR08LLLR) hit

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLL 3 hit with left | right
  · exact areaR08LLLL p w left
  · exact areaR08LLLR p w right

def boxR08LLR : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,16318180760227669),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LLRL : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LLRLL : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08LLRLL : EfficientHigh.check ruleR08LLRLL boxR08LLRLL = true := by decide +kernel

theorem areaR08LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLL boxR08LLRLL).symm.trans geometryR08LLRLL) hit

def boxR08LLRLR : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LLRLRL : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LLRLRLL : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRLRLL : EfficientHigh.check ruleR08LLRLRLL boxR08LLRLRLL = true := by decide +kernel

theorem areaR08LLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLRLL boxR08LLRLRLL).symm.trans geometryR08LLRLRLL) hit

def boxR08LLRLRLR : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LLRLRLRL : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08LLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRLRLRL : EfficientHigh.check ruleR08LLRLRLRL boxR08LLRLRLRL = true := by decide +kernel

theorem areaR08LLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLRLRL boxR08LLRLRLRL).symm.trans geometryR08LLRLRLRL) hit

def boxR08LLRLRLRR : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08LLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done))))

theorem geometryR08LLRLRLRR : EfficientHigh.check ruleR08LLRLRLRR boxR08LLRLRLRR = true := by decide +kernel

theorem areaR08LLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLRLRR boxR08LLRLRLRR).symm.trans geometryR08LLRLRLRR) hit

theorem areaR08LLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRLRLR 8 hit with left | right
  · exact areaR08LLRLRLRL p w left
  · exact areaR08LLRLRLRR p w right

theorem areaR08LLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRLRL 6 hit with left | right
  · exact areaR08LLRLRLL p w left
  · exact areaR08LLRLRLR p w right

def boxR08LLRLRR : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,13598483966856391),(10225422953944710,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRLRR : EfficientHigh.check ruleR08LLRLRR boxR08LLRLRR = true := by decide +kernel

theorem areaR08LLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLRR boxR08LLRLRR).symm.trans geometryR08LLRLRR) hit

theorem areaR08LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRLR 5 hit with left | right
  · exact areaR08LLRLRL p w left
  · exact areaR08LLRLRR p w right

theorem areaR08LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRL 4 hit with left | right
  · exact areaR08LLRLL p w left
  · exact areaR08LLRLR p w right

def boxR08LLRR : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(13598483966856391,16318180760227669),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LLRRL : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LLRRLL : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 3, 4, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRRLL : EfficientHigh.check ruleR08LLRRLL boxR08LLRRLL = true := by decide +kernel

theorem areaR08LLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRLL boxR08LLRRLL).symm.trans geometryR08LLRRLL) hit

def boxR08LLRRLR : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LLRRLRL : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRRLRL : EfficientHigh.check ruleR08LLRRLRL boxR08LLRRLRL = true := by decide +kernel

theorem areaR08LLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRLRL boxR08LLRRLRL).symm.trans geometryR08LLRRLRL) hit

def boxR08LLRRLRR : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 8]⟩,.terminal⟩] .done

theorem geometryR08LLRRLRR : EfficientHigh.check ruleR08LLRRLRR boxR08LLRRLRR = true := by decide +kernel

theorem areaR08LLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRLRR boxR08LLRRLRR).symm.trans geometryR08LLRRLRR) hit

theorem areaR08LLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRRLR 6 hit with left | right
  · exact areaR08LLRRLRL p w left
  · exact areaR08LLRRLRR p w right

theorem areaR08LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRRL 5 hit with left | right
  · exact areaR08LLRRLL p w left
  · exact areaR08LLRRLR p w right

def boxR08LLRRR : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(13598483966856391,16318180760227669),(10225422953944710,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRRR : EfficientHigh.check ruleR08LLRRR boxR08LLRRR = true := by decide +kernel

theorem areaR08LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRR boxR08LLRRR).symm.trans geometryR08LLRRR) hit

theorem areaR08LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRR 4 hit with left | right
  · exact areaR08LLRRL p w left
  · exact areaR08LLRRR p w right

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

def boxR08LR : Box := [(16506554754733027,17685594380071100),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (0,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done)))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(17685594380071100,18864634005409174),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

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

theorem source_R08 : stationaryView.lookup (878,1377,6,0) = some boxR08 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0878B001
