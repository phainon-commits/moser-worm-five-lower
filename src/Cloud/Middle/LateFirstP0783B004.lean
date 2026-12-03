import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0783B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨32096313272579328,[0, 6, 1, 7, 4]⟩,.terminal⟩,⟨⟨9197331704620544,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨30763949060728064,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-17678029156913310,-16318180760227671),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR00RL : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-17678029156913310,-16318180760227671),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR00RLL : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-17678029156913310,-16998104958570491),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨32096313272579328,[0, 6, 1, 7, 4]⟩,.terminal⟩,⟨⟨9197331704620544,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨30763949060728064,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(0,7074237752028440),(-16998104958570491,-16318180760227671),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR00RLRL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16998104958570491,-16318180760227671),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 4, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(0,4716158501352293),(435065621749749076,438602740625763297),(0,7074237752028440),(-16998104958570491,-16318180760227671),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 7, 8, 4, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR00RLRR : EfficientHigh.check ruleR00RLRR boxR00RLRR = true := by decide +kernel

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRR boxR00RLRR).symm.trans geometryR00RLRR) hit

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 1 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-17678029156913310,-16318180760227671),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨32096313272579328,[0, 6, 1, 7, 4]⟩,.terminal⟩,⟨⟨9197331704620544,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨30763949060728064,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (783,2238,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨49337754682507008,[6, 1, 7, 8, 0]⟩,.terminal⟩,⟨⟨1507189240103168,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨7870894654985728,[0, 6, 1, 11, 4]⟩,.terminal⟩,⟨⟨13341755460332032,[0, 9, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (783,2243,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR02L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(12916323731298582,13454503886769356),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit

def boxR02LLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(13454503886769356,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨20927932890445824,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨51129661147482112,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-9518938776799475,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨20927932890445824,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨51129661147482112,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨20927932890445824,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨51129661147482112,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (783,2289,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(11435269957841521,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03L : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(11435269957841521,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LL : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(11435269957841521,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 7, 4, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit

def boxR03LR : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(11435269957841521,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨6126970019291904,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨11626063333756416,[0, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨44610046835128832,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨9694513849750784,[0, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(11435269957841521,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨6126970019291904,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨11626063333756416,[0, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨44610046835128832,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨9694513849750784,[0, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (783,2315,7,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-15844029541667118,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(11935914592001998,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 7, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (783,2322,8,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR05L : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def boxR05LL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,13454503886769356),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(13454503886769356,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (783,2325,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,13454503886769356),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(13454503886769356,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (783,2325,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR07L : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def boxR07LL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,13454503886769356),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(13454503886769356,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (783,2325,7,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,13454503886769356),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(13454503886769356,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (783,2325,8,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR09L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,9956332876209323),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR09LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,9956332876209323),(-9518938776799475,-9178976677628066),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 8, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (1,0) .done .done)))) .done) .done)) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,9956332876209323),(-9178976677628066,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨43550142312933120,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17430166216966656,[0, 6, 1, 7, 4]⟩,.terminal⟩,⟨⟨11077285508028160,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9956332876209323,10225422953944710),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨43550142312933120,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17430166216966656,[0, 6, 1, 7, 4]⟩,.terminal⟩,⟨⟨11077285508028160,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (783,2336,7,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8839014578456656,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8839014578456656,-8499052479285246),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8839014578456656,-8499052479285246),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8839014578456656,-8499052479285246),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 7, 8, 4, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8499052479285246,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨52091487192200448,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨1890675279847936,[0, 6, 1, 8]⟩,.terminal⟩,⟨⟨2712996089363456,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨15362435476516096,[0, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (783,2338,7,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8839014578456656,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (783,2338,12,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (783,2342,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(13992684042240130,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (783,2347,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR14L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,13454503886769356),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,13185413809033969),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit

def boxR14LLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(13185413809033969,13454503886769356),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(13454503886769356,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (783,2347,12,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,10611356628042660),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(10077686151192509,10763603109415485),(-20749884202570883,-19037877553598949),(12916323731298582,13737982064594268),(-8839014578456656,-8159090380113836),(2152720621883097,3229080932824645)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 7, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (783,2912,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0783B004
