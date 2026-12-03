import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0878B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(2520685608141537,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨41306870362825216,[4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656275825909760,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨5282248185053184,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1812199664139776,[9, 1, 4, 12, 0]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,3) (.branch (0,0) (.branch (2,3) .done .done) .done) .done))

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (878,224,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10791409414378782),(5439393586742556,10597133493941244),(8610882487532388,13068383269117120),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (878,345,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,12523138587126868),(0,5439393586742556),(8610882487532388,16658799889548717),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (878,345,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,12523138587126868),(0,5439393586742556),(8610882487532388,16679226055730649),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (878,345,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,15917034942063990),(8159090380113834,8839014578456653),(4305441243766194,8610882487532388),(0,5439393586742556),(5883808797971477,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (878,413,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(5730277123506744,8610882487532388),(5439393586742556,10723693290381639),(10661679083800717,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 3, 1, 8, 4, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (878,413,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(8610882487532388,12378643655530432),(0,5439393586742556),(9762405354238959,14196973085945180),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 4, 5, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (878,413,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(2757760857133843,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 3, 1, 8, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (878,418,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (878,1222,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(0,5439393586742556),(8610882487532388,16596856299409953),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,16596856299409953),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRLL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRLLL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(10611356628042660,12379916066049770),(0,5439393586742556),(8610882487532388,16596856299409953),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLL : EfficientHigh.check ruleR09RRLLL boxR09RRLLL = true := by decide +kernel

theorem areaR09RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLL boxR09RRLLL).symm.trans geometryR09RRLLL) hit

def boxR09RRLLR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRLLRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLRL : EfficientHigh.check ruleR09RRLLRL boxR09RRLLRL = true := by decide +kernel

theorem areaR09RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRL boxR09RRLLRL).symm.trans geometryR09RRLLRL) hit

def boxR09RRLLRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRLLRRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def boxR09RRLLRRLL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR09RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLRRLL : EfficientHigh.check ruleR09RRLLRRLL boxR09RRLLRRLL = true := by decide +kernel

theorem areaR09RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRRLL boxR09RRLLRRLL).symm.trans geometryR09RRLLRRLL) hit

def boxR09RRLLRRLR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR09RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09RRLLRRLR : EfficientHigh.check ruleR09RRLLRRLR boxR09RRLLRRLR = true := by decide +kernel

theorem areaR09RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRRLR boxR09RRLLRRLR).symm.trans geometryR09RRLLRRLR) hit

theorem areaR09RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLRRL 6 hit with left | right
  · exact areaR09RRLLRRLL p w left
  · exact areaR09RRLLRRLR p w right

def boxR09RRLLRRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR09RRLLRRRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR09RRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLRRRL : EfficientHigh.check ruleR09RRLLRRRL boxR09RRLLRRRL = true := by decide +kernel

theorem areaR09RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRRRL boxR09RRLLRRRL).symm.trans geometryR09RRLLRRRL) hit

def boxR09RRLLRRRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR09RRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLRRRR : EfficientHigh.check ruleR09RRLLRRRR boxR09RRLLRRRR = true := by decide +kernel

theorem areaR09RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRRRR boxR09RRLLRRRR).symm.trans geometryR09RRLLRRRR) hit

theorem areaR09RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLRRR 6 hit with left | right
  · exact areaR09RRLLRRRL p w left
  · exact areaR09RRLLRRRR p w right

theorem areaR09RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLRR 8 hit with left | right
  · exact areaR09RRLLRRL p w left
  · exact areaR09RRLLRRR p w right

theorem areaR09RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLR 8 hit with left | right
  · exact areaR09RRLLRL p w left
  · exact areaR09RRLLRR p w right

theorem areaR09RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLL 2 hit with left | right
  · exact areaR09RRLLL p w left
  · exact areaR09RRLLR p w right

def boxR09RRLR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRLRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(10611356628042660,12379916066049770),(0,5439393586742556),(8610882487532388,16596856299409953),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLRL : EfficientHigh.check ruleR09RRLRL boxR09RRLRL = true := by decide +kernel

theorem areaR09RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRL boxR09RRLRL).symm.trans geometryR09RRLRL) hit

def boxR09RRLRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRLRRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR09RRLRRL : EfficientHigh.check ruleR09RRLRRL boxR09RRLRRL = true := by decide +kernel

theorem areaR09RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRRL boxR09RRLRRL).symm.trans geometryR09RRLRRL) hit

def boxR09RRLRRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRLRRRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def boxR09RRLRRRLL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR09RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR09RRLRRRLL : EfficientHigh.check ruleR09RRLRRRLL boxR09RRLRRRLL = true := by decide +kernel

theorem areaR09RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRRRLL boxR09RRLRRRLL).symm.trans geometryR09RRLRRRLL) hit

def boxR09RRLRRRLR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR09RRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR09RRLRRRLR : EfficientHigh.check ruleR09RRLRRRLR boxR09RRLRRRLR = true := by decide +kernel

theorem areaR09RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRRRLR boxR09RRLRRRLR).symm.trans geometryR09RRLRRRLR) hit

theorem areaR09RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLRRRL 6 hit with left | right
  · exact areaR09RRLRRRLL p w left
  · exact areaR09RRLRRRLR p w right

def boxR09RRLRRRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR09RRLRRRRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR09RRLRRRRL : FullHigh.Rule := .corner [⟨⟨39727725913473280,[8, 4, 0, 9, 7, 1]⟩,.terminal⟩,⟨⟨32329868124454656,[0, 9, 1, 8, 4]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR09RRLRRRRL : EfficientHigh.check ruleR09RRLRRRRL boxR09RRLRRRRL = true := by decide +kernel

theorem areaR09RRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRRRRL boxR09RRLRRRRL).symm.trans geometryR09RRLRRRRL) hit

def boxR09RRLRRRRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR09RRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR09RRLRRRRR : EfficientHigh.check ruleR09RRLRRRRR boxR09RRLRRRRR = true := by decide +kernel

theorem areaR09RRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLRRRRR boxR09RRLRRRRR).symm.trans geometryR09RRLRRRRR) hit

theorem areaR09RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLRRRR 6 hit with left | right
  · exact areaR09RRLRRRRL p w left
  · exact areaR09RRLRRRRR p w right

theorem areaR09RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLRRR 8 hit with left | right
  · exact areaR09RRLRRRL p w left
  · exact areaR09RRLRRRR p w right

theorem areaR09RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLRR 8 hit with left | right
  · exact areaR09RRLRRL p w left
  · exact areaR09RRLRRR p w right

theorem areaR09RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLR 2 hit with left | right
  · exact areaR09RRLRL p w left
  · exact areaR09RRLRR p w right

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRL 5 hit with left | right
  · exact areaR09RRLL p w left
  · exact areaR09RRLR p w right

def boxR09RRR : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,16596856299409953),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 0 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (878,1222,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRLL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRLLL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(10611356628042660,12379916066049770),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLLL : EfficientHigh.check ruleR10RRLLL boxR10RRLLL = true := by decide +kernel

theorem areaR10RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLL boxR10RRLLL).symm.trans geometryR10RRLLL) hit

def boxR10RRLLR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRLLRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLLRL : EfficientHigh.check ruleR10RRLLRL boxR10RRLLRL = true := by decide +kernel

theorem areaR10RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRL boxR10RRLLRL).symm.trans geometryR10RRLLRL) hit

def boxR10RRLLRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRLLRRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR10RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) (.branch (2,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done) .done)

theorem geometryR10RRLLRRL : EfficientHigh.check ruleR10RRLLRRL boxR10RRLLRRL = true := by decide +kernel

theorem areaR10RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRRL boxR10RRLLRRL).symm.trans geometryR10RRLLRRL) hit

def boxR10RRLLRRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR10RRLLRRRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR10RRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLLRRRL : EfficientHigh.check ruleR10RRLLRRRL boxR10RRLLRRRL = true := by decide +kernel

theorem areaR10RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRRRL boxR10RRLLRRRL).symm.trans geometryR10RRLLRRRL) hit

def boxR10RRLLRRRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR10RRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLLRRRR : EfficientHigh.check ruleR10RRLLRRRR boxR10RRLLRRRR = true := by decide +kernel

theorem areaR10RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRRRR boxR10RRLLRRRR).symm.trans geometryR10RRLLRRRR) hit

theorem areaR10RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLLRRR 4 hit with left | right
  · exact areaR10RRLLRRRL p w left
  · exact areaR10RRLLRRRR p w right

theorem areaR10RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLLRR 8 hit with left | right
  · exact areaR10RRLLRRL p w left
  · exact areaR10RRLLRRR p w right

theorem areaR10RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLLR 8 hit with left | right
  · exact areaR10RRLLRL p w left
  · exact areaR10RRLLRR p w right

theorem areaR10RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLL 2 hit with left | right
  · exact areaR10RRLLL p w left
  · exact areaR10RRLLR p w right

def boxR10RRLR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRLRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(10611356628042660,12379916066049770),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLRL : EfficientHigh.check ruleR10RRLRL boxR10RRLRL = true := by decide +kernel

theorem areaR10RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRL boxR10RRLRL).symm.trans geometryR10RRLRL) hit

def boxR10RRLRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRLRRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLRRL : EfficientHigh.check ruleR10RRLRRL boxR10RRLRRL = true := by decide +kernel

theorem areaR10RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRL boxR10RRLRRL).symm.trans geometryR10RRLRRL) hit

def boxR10RRLRRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRLRRRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR10RRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) (.branch (2,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done) .done)

theorem geometryR10RRLRRRL : EfficientHigh.check ruleR10RRLRRRL boxR10RRLRRRL = true := by decide +kernel

theorem areaR10RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRL boxR10RRLRRRL).symm.trans geometryR10RRLRRRL) hit

def boxR10RRLRRRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR10RRLRRRRL : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR10RRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLRRRRL : EfficientHigh.check ruleR10RRLRRRRL boxR10RRLRRRRL = true := by decide +kernel

theorem areaR10RRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRRL boxR10RRLRRRRL).symm.trans geometryR10RRLRRRRL) hit

def boxR10RRLRRRRR : Box := [(14148475504056880,16506554754733027),(339563412097365133,353711887601422013),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR10RRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RRLRRRRR : EfficientHigh.check ruleR10RRLRRRRR boxR10RRLRRRRR = true := by decide +kernel

theorem areaR10RRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRRR boxR10RRLRRRRR).symm.trans geometryR10RRLRRRRR) hit

theorem areaR10RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRRRR 4 hit with left | right
  · exact areaR10RRLRRRRL p w left
  · exact areaR10RRLRRRRR p w right

theorem areaR10RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRRR 8 hit with left | right
  · exact areaR10RRLRRRL p w left
  · exact areaR10RRLRRRR p w right

theorem areaR10RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRR 8 hit with left | right
  · exact areaR10RRLRRL p w left
  · exact areaR10RRLRRR p w right

theorem areaR10RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLR 2 hit with left | right
  · exact areaR10RRLRL p w left
  · exact areaR10RRLRR p w right

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRL 5 hit with left | right
  · exact areaR10RRLL p w left
  · exact areaR10RRLR p w right

def boxR10RRR : Box := [(16506554754733027,18864634005409174),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 0 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (878,1222,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(0,7074237752028440),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRLL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRLLL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(10611356628042660,12379916066049770),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLL : EfficientHigh.check ruleR11RRLLL boxR11RRLLL = true := by decide +kernel

theorem areaR11RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLL boxR11RRLLL).symm.trans geometryR11RRLLL) hit

def boxR11RRLLR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRLLRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RRLLRLL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,1076360310941548)]

def ruleR11RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 4, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLRLL : EfficientHigh.check ruleR11RRLLRLL boxR11RRLLRLL = true := by decide +kernel

theorem areaR11RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRLL boxR11RRLLRLL).symm.trans geometryR11RRLLRLL) hit

def boxR11RRLLRLR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR11RRLLRLRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR11RRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLRLRL : EfficientHigh.check ruleR11RRLLRLRL boxR11RRLLRLRL = true := by decide +kernel

theorem areaR11RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRLRL boxR11RRLLRLRL).symm.trans geometryR11RRLLRLRL) hit

def boxR11RRLLRLRR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR11RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLRLRR : EfficientHigh.check ruleR11RRLLRLRR boxR11RRLLRLRR = true := by decide +kernel

theorem areaR11RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRLRR boxR11RRLLRLRR).symm.trans geometryR11RRLLRLRR) hit

theorem areaR11RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRLR 4 hit with left | right
  · exact areaR11RRLLRLRL p w left
  · exact areaR11RRLLRLRR p w right

theorem areaR11RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRL 8 hit with left | right
  · exact areaR11RRLLRLL p w left
  · exact areaR11RRLLRLR p w right

def boxR11RRLLRR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRLLRRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def boxR11RRLLRRLL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR11RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR11RRLLRRLL : EfficientHigh.check ruleR11RRLLRRLL boxR11RRLLRRLL = true := by decide +kernel

theorem areaR11RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRLL boxR11RRLLRRLL).symm.trans geometryR11RRLLRRLL) hit

def boxR11RRLLRRLR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR11RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLRRLR : EfficientHigh.check ruleR11RRLLRRLR boxR11RRLLRRLR = true := by decide +kernel

theorem areaR11RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRLR boxR11RRLLRRLR).symm.trans geometryR11RRLLRRLR) hit

theorem areaR11RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRRL 4 hit with left | right
  · exact areaR11RRLLRRLL p w left
  · exact areaR11RRLLRRLR p w right

def boxR11RRLLRRR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR11RRLLRRRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR11RRLLRRRLL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR11RRLLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLRRRLL : EfficientHigh.check ruleR11RRLLRRRLL boxR11RRLLRRRLL = true := by decide +kernel

theorem areaR11RRLLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRRLL boxR11RRLLRRRLL).symm.trans geometryR11RRLLRRRLL) hit

def boxR11RRLLRRRLR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR11RRLLRRRLRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,3767261088295419)]

def boxR11RRLLRRRLRLL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,3767261088295419)]

def ruleR11RRLLRRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLRRRLRLL : EfficientHigh.check ruleR11RRLLRRRLRLL boxR11RRLLRRRLRLL = true := by decide +kernel

theorem areaR11RRLLRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRRLRLL boxR11RRLLRRRLRLL).symm.trans geometryR11RRLLRRRLRLL) hit

def boxR11RRLLRRRLRLR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,3767261088295419)]

def boxR11RRLLRRRLRLRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(3229080932824645,3767261088295419)]

def ruleR11RRLLRRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLRRRLRLRL : EfficientHigh.check ruleR11RRLLRRRLRLRL boxR11RRLLRRRLRLRL = true := by decide +kernel

theorem areaR11RRLLRRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRRLRLRL boxR11RRLLRRRLRLRL).symm.trans geometryR11RRLLRRRLRLRL) hit

def boxR11RRLLRRRLRLRR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(11839963420357033,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(3229080932824645,3767261088295419)]

def ruleR11RRLLRRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLRRRLRLRR : EfficientHigh.check ruleR11RRLLRRRLRLRR boxR11RRLLRRRLRLRR = true := by decide +kernel

theorem areaR11RRLLRRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRRLRLRR boxR11RRLLRRRLRLRR).symm.trans geometryR11RRLLRRRLRLRR) hit

theorem areaR11RRLLRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRRRLRLR 6 hit with left | right
  · exact areaR11RRLLRRRLRLRL p w left
  · exact areaR11RRLLRRRLRLRR p w right

theorem areaR11RRLLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRRRLRL 4 hit with left | right
  · exact areaR11RRLLRRRLRLL p w left
  · exact areaR11RRLLRRRLRLR p w right

def boxR11RRLLRRRLRR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3767261088295419,4305441243766194)]

def ruleR11RRLLRRRLRR : FullHigh.Rule := .corner [⟨⟨51143992151194880,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨8576473883288832,[11, 4, 5, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨12337128003444224,[0, 9, 2, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11RRLLRRRLRR : EfficientHigh.check ruleR11RRLLRRRLRR boxR11RRLLRRRLRR = true := by decide +kernel

theorem areaR11RRLLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRRLRR boxR11RRLLRRRLRR).symm.trans geometryR11RRLLRRRLRR) hit

theorem areaR11RRLLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRRRLR 8 hit with left | right
  · exact areaR11RRLLRRRLRL p w left
  · exact areaR11RRLLRRRLRR p w right

theorem areaR11RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRRRL 4 hit with left | right
  · exact areaR11RRLLRRRLL p w left
  · exact areaR11RRLLRRRLR p w right

def boxR11RRLLRRRR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR11RRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11RRLLRRRR : EfficientHigh.check ruleR11RRLLRRRR boxR11RRLLRRRR = true := by decide +kernel

theorem areaR11RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRRR boxR11RRLLRRRR).symm.trans geometryR11RRLLRRRR) hit

theorem areaR11RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRRR 4 hit with left | right
  · exact areaR11RRLLRRRL p w left
  · exact areaR11RRLLRRRR p w right

theorem areaR11RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRR 8 hit with left | right
  · exact areaR11RRLLRRL p w left
  · exact areaR11RRLLRRR p w right

theorem areaR11RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLR 8 hit with left | right
  · exact areaR11RRLLRL p w left
  · exact areaR11RRLLRR p w right

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLL 2 hit with left | right
  · exact areaR11RRLLL p w left
  · exact areaR11RRLLR p w right

def boxR11RRLR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRLRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(10611356628042660,12379916066049770),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLRL : EfficientHigh.check ruleR11RRLRL boxR11RRLRL = true := by decide +kernel

theorem areaR11RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRL boxR11RRLRL).symm.trans geometryR11RRLRL) hit

def boxR11RRLRR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRLRRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RRLRRLL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,1076360310941548)]

def ruleR11RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLRRLL : EfficientHigh.check ruleR11RRLRRLL boxR11RRLRRLL = true := by decide +kernel

theorem areaR11RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRLL boxR11RRLRRLL).symm.trans geometryR11RRLRRLL) hit

def boxR11RRLRRLR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR11RRLRRLRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR11RRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLRRLRL : EfficientHigh.check ruleR11RRLRRLRL boxR11RRLRRLRL = true := by decide +kernel

theorem areaR11RRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRLRL boxR11RRLRRLRL).symm.trans geometryR11RRLRRLRL) hit

def boxR11RRLRRLRR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR11RRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11RRLRRLRR : EfficientHigh.check ruleR11RRLRRLRR boxR11RRLRRLRR = true := by decide +kernel

theorem areaR11RRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRLRR boxR11RRLRRLRR).symm.trans geometryR11RRLRRLRR) hit

theorem areaR11RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRLR 4 hit with left | right
  · exact areaR11RRLRRLRL p w left
  · exact areaR11RRLRRLRR p w right

theorem areaR11RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRL 8 hit with left | right
  · exact areaR11RRLRRLL p w left
  · exact areaR11RRLRRLR p w right

def boxR11RRLRRR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRLRRRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def boxR11RRLRRRLL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR11RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11RRLRRRLL : EfficientHigh.check ruleR11RRLRRRLL boxR11RRLRRRLL = true := by decide +kernel

theorem areaR11RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRRLL boxR11RRLRRRLL).symm.trans geometryR11RRLRRRLL) hit

def boxR11RRLRRRLR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR11RRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11RRLRRRLR : EfficientHigh.check ruleR11RRLRRRLR boxR11RRLRRRLR = true := by decide +kernel

theorem areaR11RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRRLR boxR11RRLRRRLR).symm.trans geometryR11RRLRRRLR) hit

theorem areaR11RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRRL 4 hit with left | right
  · exact areaR11RRLRRRLL p w left
  · exact areaR11RRLRRRLR p w right

def boxR11RRLRRRR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR11RRLRRRRL : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR11RRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11RRLRRRRL : EfficientHigh.check ruleR11RRLRRRRL boxR11RRLRRRRL = true := by decide +kernel

theorem areaR11RRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRRRL boxR11RRLRRRRL).symm.trans geometryR11RRLRRRRL) hit

def boxR11RRLRRRRR : Box := [(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR11RRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11RRLRRRRR : EfficientHigh.check ruleR11RRLRRRRR boxR11RRLRRRRR = true := by decide +kernel

theorem areaR11RRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRRRRR boxR11RRLRRRRR).symm.trans geometryR11RRLRRRRR) hit

theorem areaR11RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRRR 4 hit with left | right
  · exact areaR11RRLRRRRL p w left
  · exact areaR11RRLRRRRR p w right

theorem areaR11RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRRR 8 hit with left | right
  · exact areaR11RRLRRRL p w left
  · exact areaR11RRLRRRR p w right

theorem areaR11RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLRR 8 hit with left | right
  · exact areaR11RRLRRL p w left
  · exact areaR11RRLRRR p w right

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLR 2 hit with left | right
  · exact areaR11RRLRL p w left
  · exact areaR11RRLRR p w right

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 5 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(16506554754733027,18864634005409174),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 0 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (878,1222,8,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRLLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,12379916066049770),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLL : EfficientHigh.check ruleR12RRLLL boxR12RRLLL = true := by decide +kernel

theorem areaR12RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLL boxR12RRLLL).symm.trans geometryR12RRLLL) hit

def boxR12RRLLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)

theorem geometryR12RRLLR : EfficientHigh.check ruleR12RRLLR boxR12RRLLR = true := by decide +kernel

theorem areaR12RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLR boxR12RRLLR).symm.trans geometryR12RRLLR) hit

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLL 2 hit with left | right
  · exact areaR12RRLLL p w left
  · exact areaR12RRLLR p w right

def boxR12RRLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLR : EfficientHigh.check ruleR12RRLR boxR12RRLR = true := by decide +kernel

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLR boxR12RRLR).symm.trans geometryR12RRLR) hit

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 5 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (878,1222,9,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRLLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,12379916066049770),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLL : EfficientHigh.check ruleR13RRLLL boxR13RRLLL = true := by decide +kernel

theorem areaR13RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLL boxR13RRLLL).symm.trans geometryR13RRLLL) hit

def boxR13RRLLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRLLRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RRLLRLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,1076360310941548)]

def boxR13RRLLRLLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,1076360310941548)]

def ruleR13RRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLLRLLL : EfficientHigh.check ruleR13RRLLRLLL boxR13RRLLRLLL = true := by decide +kernel

theorem areaR13RRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLLL boxR13RRLLRLLL).symm.trans geometryR13RRLLRLLL) hit

def boxR13RRLLRLLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,1076360310941548)]

def ruleR13RRLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RRLLRLLR : EfficientHigh.check ruleR13RRLLRLLR boxR13RRLLRLLR = true := by decide +kernel

theorem areaR13RRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLLR boxR13RRLLRLLR).symm.trans geometryR13RRLLRLLR) hit

theorem areaR13RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRLL 6 hit with left | right
  · exact areaR13RRLLRLLL p w left
  · exact areaR13RRLLRLLR p w right

def boxR13RRLLRLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR13RRLLRLRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR13RRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLRLRL : EfficientHigh.check ruleR13RRLLRLRL boxR13RRLLRLRL = true := by decide +kernel

theorem areaR13RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLRL boxR13RRLLRLRL).symm.trans geometryR13RRLLRLRL) hit

def boxR13RRLLRLRR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR13RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RRLLRLRR : EfficientHigh.check ruleR13RRLLRLRR boxR13RRLLRLRR = true := by decide +kernel

theorem areaR13RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLRR boxR13RRLLRLRR).symm.trans geometryR13RRLLRLRR) hit

theorem areaR13RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRLR 6 hit with left | right
  · exact areaR13RRLLRLRL p w left
  · exact areaR13RRLLRLRR p w right

theorem areaR13RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRL 8 hit with left | right
  · exact areaR13RRLLRLL p w left
  · exact areaR13RRLLRLR p w right

def boxR13RRLLRR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RRLLRRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def boxR13RRLLRRLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR13RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLRRLL : EfficientHigh.check ruleR13RRLLRRLL boxR13RRLLRRLL = true := by decide +kernel

theorem areaR13RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRLL boxR13RRLLRRLL).symm.trans geometryR13RRLLRRLL) hit

def boxR13RRLLRRLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR13RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RRLLRRLR : EfficientHigh.check ruleR13RRLLRRLR boxR13RRLLRRLR = true := by decide +kernel

theorem areaR13RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRLR boxR13RRLLRRLR).symm.trans geometryR13RRLLRRLR) hit

theorem areaR13RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRRL 6 hit with left | right
  · exact areaR13RRLLRRLL p w left
  · exact areaR13RRLLRRLR p w right

def boxR13RRLLRRR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR13RRLLRRRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR13RRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR13RRLLRRRL : EfficientHigh.check ruleR13RRLLRRRL boxR13RRLLRRRL = true := by decide +kernel

theorem areaR13RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRRL boxR13RRLLRRRL).symm.trans geometryR13RRLLRRRL) hit

def boxR13RRLLRRRR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR13RRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLRRRR : EfficientHigh.check ruleR13RRLLRRRR boxR13RRLLRRRR = true := by decide +kernel

theorem areaR13RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRRR boxR13RRLLRRRR).symm.trans geometryR13RRLLRRRR) hit

theorem areaR13RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRRR 6 hit with left | right
  · exact areaR13RRLLRRRL p w left
  · exact areaR13RRLLRRRR p w right

theorem areaR13RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRR 8 hit with left | right
  · exact areaR13RRLLRRL p w left
  · exact areaR13RRLLRRR p w right

theorem areaR13RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLR 8 hit with left | right
  · exact areaR13RRLLRL p w left
  · exact areaR13RRLLRR p w right

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLL 2 hit with left | right
  · exact areaR13RRLLL p w left
  · exact areaR13RRLLR p w right

def boxR13RRLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLR : EfficientHigh.check ruleR13RRLR boxR13RRLR = true := by decide +kernel

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLR boxR13RRLR).symm.trans geometryR13RRLR) hit

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 5 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 0 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (878,1222,12,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(0,5439393586742556),(8610882487532388,17202956501868997),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17202956501868997),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRLLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,12379916066049770),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLLL : EfficientHigh.check ruleR14RRLLL boxR14RRLLL = true := by decide +kernel

theorem areaR14RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLL boxR14RRLLL).symm.trans geometryR14RRLLL) hit

def boxR14RRLLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRLLRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRLLRLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,1076360310941548)]

def ruleR14RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR14RRLLRLL : EfficientHigh.check ruleR14RRLLRLL boxR14RRLLRLL = true := by decide +kernel

theorem areaR14RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRLL boxR14RRLLRLL).symm.trans geometryR14RRLLRLL) hit

def boxR14RRLLRLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR14RRLLRLR : FullHigh.Rule := .corner [⟨⟨37700187456497152,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨34357406581430784,[0, 9, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14RRLLRLR : EfficientHigh.check ruleR14RRLLRLR boxR14RRLLRLR = true := by decide +kernel

theorem areaR14RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRLR boxR14RRLLRLR).symm.trans geometryR14RRLLRLR) hit

theorem areaR14RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLRL 8 hit with left | right
  · exact areaR14RRLLRLL p w left
  · exact areaR14RRLLRLR p w right

def boxR14RRLLRR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRLLRRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def boxR14RRLLRRLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR14RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14RRLLRRLL : EfficientHigh.check ruleR14RRLLRRLL boxR14RRLLRRLL = true := by decide +kernel

theorem areaR14RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRRLL boxR14RRLLRRLL).symm.trans geometryR14RRLLRRLL) hit

def boxR14RRLLRRLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR14RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 8, 4, 5]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLLRRLR : EfficientHigh.check ruleR14RRLLRRLR boxR14RRLLRRLR = true := by decide +kernel

theorem areaR14RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRRLR boxR14RRLLRRLR).symm.trans geometryR14RRLLRRLR) hit

theorem areaR14RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLRRL 6 hit with left | right
  · exact areaR14RRLLRRLL p w left
  · exact areaR14RRLLRRLR p w right

def boxR14RRLLRRR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR14RRLLRRRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR14RRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLLRRRL : EfficientHigh.check ruleR14RRLLRRRL boxR14RRLLRRRL = true := by decide +kernel

theorem areaR14RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRRRL boxR14RRLLRRRL).symm.trans geometryR14RRLLRRRL) hit

def boxR14RRLLRRRR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR14RRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLLRRRR : EfficientHigh.check ruleR14RRLLRRRR boxR14RRLLRRRR = true := by decide +kernel

theorem areaR14RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRRRR boxR14RRLLRRRR).symm.trans geometryR14RRLLRRRR) hit

theorem areaR14RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLRRR 6 hit with left | right
  · exact areaR14RRLLRRRL p w left
  · exact areaR14RRLLRRRR p w right

theorem areaR14RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLRR 8 hit with left | right
  · exact areaR14RRLLRRL p w left
  · exact areaR14RRLLRRR p w right

theorem areaR14RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLR 8 hit with left | right
  · exact areaR14RRLLRL p w left
  · exact areaR14RRLLRR p w right

theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLL 2 hit with left | right
  · exact areaR14RRLLL p w left
  · exact areaR14RRLLR p w right

def boxR14RRLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR14RRLR : EfficientHigh.check ruleR14RRLR boxR14RRLR = true := by decide +kernel

theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLR boxR14RRLR).symm.trans geometryR14RRLR) hit

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 5 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right

def boxR14RRR : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(0,5439393586742556),(8610882487532388,17202956501868997),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 0 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (878,1222,14,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(0,7074237752028440),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 8, 4, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RRLL : EfficientHigh.check ruleR15RRLL boxR15RRLL = true := by decide +kernel

theorem areaR15RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLL boxR15RRLL).symm.trans geometryR15RRLL) hit

def boxR15RRLR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRLRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(10611356628042660,12379916066049770),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RRLRL : EfficientHigh.check ruleR15RRLRL boxR15RRLRL = true := by decide +kernel

theorem areaR15RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLRL boxR15RRLRL).symm.trans geometryR15RRLRL) hit

def boxR15RRLRR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRLRRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RRLRRL : FullHigh.Rule := .corner [⟨⟨32260793869754368,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨39796800168173568,[0, 9, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15RRLRRL : EfficientHigh.check ruleR15RRLRRL boxR15RRLRRL = true := by decide +kernel

theorem areaR15RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLRRL boxR15RRLRRL).symm.trans geometryR15RRLRRL) hit

def boxR15RRLRRR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RRLRRRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR15RRLRRRL : FullHigh.Rule := .corner [⟨⟨32260793869754368,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨39796800168173568,[0, 9, 1, 8, 4]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR15RRLRRRL : EfficientHigh.check ruleR15RRLRRRL boxR15RRLRRRL = true := by decide +kernel

theorem areaR15RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLRRRL boxR15RRLRRRL).symm.trans geometryR15RRLRRRL) hit

def boxR15RRLRRRR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR15RRLRRRRL : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR15RRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR15RRLRRRRL : EfficientHigh.check ruleR15RRLRRRRL boxR15RRLRRRRL = true := by decide +kernel

theorem areaR15RRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLRRRRL boxR15RRLRRRRL).symm.trans geometryR15RRLRRRRL) hit

def boxR15RRLRRRRR : Box := [(14148475504056880,16506554754733027),(367860363105478894,382008838609535774),(12379916066049770,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR15RRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 8, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RRLRRRRR : EfficientHigh.check ruleR15RRLRRRRR boxR15RRLRRRRR = true := by decide +kernel

theorem areaR15RRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLRRRRR boxR15RRLRRRRR).symm.trans geometryR15RRLRRRRR) hit

theorem areaR15RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLRRRR 4 hit with left | right
  · exact areaR15RRLRRRRL p w left
  · exact areaR15RRLRRRRR p w right

theorem areaR15RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLRRR 8 hit with left | right
  · exact areaR15RRLRRRL p w left
  · exact areaR15RRLRRRR p w right

theorem areaR15RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLRR 8 hit with left | right
  · exact areaR15RRLRRL p w left
  · exact areaR15RRLRRR p w right

theorem areaR15RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLR 2 hit with left | right
  · exact areaR15RRLRL p w left
  · exact areaR15RRLRR p w right

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRL 5 hit with left | right
  · exact areaR15RRLL p w left
  · exact areaR15RRLR p w right

def boxR15RRR : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 0 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (878,1222,15,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0878B000
