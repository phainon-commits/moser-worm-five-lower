import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0268B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-16318180760227671,-13598483966856393),(4523772871397354,7005541614150888),(-10878787173485114,-6233277320416321),(4305441243766194,6465344566622992),(-10878787173485114,-5439393586742557),(-1681270842523027,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (268,2865,8,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01L : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,5381801554707742),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit

def boxR01LLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5381801554707742,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LLRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5381801554707742,5919981710178516),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LLRLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5381801554707742,5919981710178516),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01LLRLLL : EfficientHigh.check ruleR01LLRLLL boxR01LLRLLL = true := by decide +kernel

theorem areaR01LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRLLL boxR01LLRLLL).symm.trans geometryR01LLRLLL) hit

def boxR01LLRLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5381801554707742,5919981710178516),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01LLRLLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5381801554707742,5919981710178516),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01LLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLRLLRL : EfficientHigh.check ruleR01LLRLLRL boxR01LLRLLRL = true := by decide +kernel

theorem areaR01LLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRLLRL boxR01LLRLLRL).symm.trans geometryR01LLRLLRL) hit

def boxR01LLRLLRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5381801554707742,5919981710178516),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01LLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LLRLLRR : EfficientHigh.check ruleR01LLRLLRR boxR01LLRLLRR = true := by decide +kernel

theorem areaR01LLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRLLRR boxR01LLRLLRR).symm.trans geometryR01LLRLLRR) hit

theorem areaR01LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRLLR 6 hit with left | right
  · exact areaR01LLRLLRL p w left
  · exact areaR01LLRLLRR p w right

theorem areaR01LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRLL 8 hit with left | right
  · exact areaR01LLRLLL p w left
  · exact areaR01LLRLLR p w right

def boxR01LLRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5919981710178516,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LLRLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5919981710178516,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01LLRLRL : EfficientHigh.check ruleR01LLRLRL boxR01LLRLRL = true := by decide +kernel

theorem areaR01LLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRLRL boxR01LLRLRL).symm.trans geometryR01LLRLRL) hit

def boxR01LLRLRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5919981710178516,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01LLRLRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5919981710178516,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01LLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLRLRRL : EfficientHigh.check ruleR01LLRLRRL boxR01LLRLRRL = true := by decide +kernel

theorem areaR01LLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRLRRL boxR01LLRLRRL).symm.trans geometryR01LLRLRRL) hit

def boxR01LLRLRRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5919981710178516,6458161865649291),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01LLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LLRLRRR : EfficientHigh.check ruleR01LLRLRRR boxR01LLRLRRR = true := by decide +kernel

theorem areaR01LLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRLRRR boxR01LLRLRRR).symm.trans geometryR01LLRLRRR) hit

theorem areaR01LLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRLRR 6 hit with left | right
  · exact areaR01LLRLRRL p w left
  · exact areaR01LLRLRRR p w right

theorem areaR01LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRLR 8 hit with left | right
  · exact areaR01LLRLRL p w left
  · exact areaR01LLRLRR p w right

theorem areaR01LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRL 4 hit with left | right
  · exact areaR01LLRLL p w left
  · exact areaR01LLRLR p w right

def boxR01LLRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(5381801554707742,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01LLRR : EfficientHigh.check ruleR01LLRR boxR01LLRR = true := by decide +kernel

theorem areaR01LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRR boxR01LLRR).symm.trans geometryR01LLRR) hit

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLR 5 hit with left | right
  · exact areaR01LLRL p w left
  · exact areaR01LLRR p w right

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(17685594380071100,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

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

theorem source_R01 : stationaryView.lookup (268,2881,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-538180155470775,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (268,2930,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(2635077038676748,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done .done) .done)

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (268,2946,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(5627688006299006,8610882487532388),(-5439393586742557,0),(4830792265194455,8610882487532388),(-5439393586742557,0),(-3348816875109650,0)]

def boxR04L : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(5627688006299006,8610882487532388),(-5439393586742557,0),(4830792265194455,8610882487532388),(-5439393586742557,0),(-3348816875109650,0)]

def boxR04LL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(5627688006299006,7119285246915697),(-5439393586742557,0),(4830792265194455,8610882487532388),(-5439393586742557,0),(-3348816875109650,0)]

def boxR04LLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(5627688006299006,6373486626607351),(-5439393586742557,0),(4830792265194455,8610882487532388),(-5439393586742557,0),(-3348816875109650,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit

def boxR04LLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(6373486626607351,7119285246915697),(-5439393586742557,0),(4830792265194455,8610882487532388),(-5439393586742557,0),(-3348816875109650,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 4 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(7119285246915697,8610882487532388),(-5439393586742557,0),(4830792265194455,8610882487532388),(-5439393586742557,0),(-3348816875109650,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(17685594380071100,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(5627688006299006,8610882487532388),(-5439393586742557,0),(4830792265194455,8610882487532388),(-5439393586742557,0),(-3348816875109650,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (268,3042,13,0) = some boxR04 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0268B002
