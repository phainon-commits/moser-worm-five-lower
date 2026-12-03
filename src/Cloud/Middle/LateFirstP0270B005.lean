import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-2719696793371279,0),(4305441243766194,6055206432301974)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (270,8022,10,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(4305441243766194,6076538362440962)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (270,8022,13,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8341792409797000,8610882487532388),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-5439393586742557,-2719696793371279),(808623114534223,2152720621883097)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (270,8027,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(7074237752028440,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨62058303495495168,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9999290542432768,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(7074237752028440,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RL : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RLL : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨62058303495495168,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9999290542432768,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RLRL : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RLRLL : Box := [(7074237752028440,8253277377366513),(125567720098504814,126451999817508369),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RLRLL : FullHigh.Rule := .corner [⟨⟨62058303495495168,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9999290542432768,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RLRLL : EfficientHigh.check ruleR03RLRLL boxR03RLRLL = true := by decide +kernel

theorem areaR03RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLL boxR03RLRLL).symm.trans geometryR03RLRLL) hit

def boxR03RLRLR : Box := [(7074237752028440,8253277377366513),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RLRLRL : Box := [(7074237752028440,8253277377366513),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8341792409797000),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RLRLRL : FullHigh.Rule := .corner [⟨⟨62058303495495168,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9999290542432768,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RLRLRL : EfficientHigh.check ruleR03RLRLRL boxR03RLRLRL = true := by decide +kernel

theorem areaR03RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLRL boxR03RLRLRL).symm.trans geometryR03RLRLRL) hit

def boxR03RLRLRR : Box := [(7074237752028440,8253277377366513),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RLRLRRL : Box := [(7074237752028440,8253277377366513),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RLRLRRLL : Box := [(7074237752028440,8253277377366513),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03RLRLRRLLL : Box := [(7074237752028440,7663757564697476),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03RLRLRRLLLL : Box := [(7074237752028440,7663757564697476),(126451999817508369,126894139677010146),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03RLRLRRLLLL : FullHigh.Rule := .corner [⟨⟨62058303495495168,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9999290542432768,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RLRLRRLLLL : EfficientHigh.check ruleR03RLRLRRLLLL boxR03RLRLRRLLLL = true := by decide +kernel

theorem areaR03RLRLRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLRRLLLL boxR03RLRLRRLLLL).symm.trans geometryR03RLRLRRLLLL) hit

def boxR03RLRLRRLLLR : Box := [(7074237752028440,7663757564697476),(126894139677010146,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03RLRLRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR03RLRLRRLLLR : EfficientHigh.check ruleR03RLRLRRLLLR boxR03RLRLRRLLLR = true := by decide +kernel

theorem areaR03RLRLRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLRRLLLR boxR03RLRLRRLLLR).symm.trans geometryR03RLRLRRLLLR) hit

theorem areaR03RLRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRLRRLLL 1 hit with left | right
  · exact areaR03RLRLRRLLLL p w left
  · exact areaR03RLRLRRLLLR p w right

def boxR03RLRLRRLLR : Box := [(7663757564697476,8253277377366513),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03RLRLRRLLR : FullHigh.Rule := .corner [⟨⟨62058303495495168,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9999290542432768,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RLRLRRLLR : EfficientHigh.check ruleR03RLRLRRLLR boxR03RLRLRRLLR = true := by decide +kernel

theorem areaR03RLRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLRRLLR boxR03RLRLRRLLR).symm.trans geometryR03RLRLRRLLR) hit

theorem areaR03RLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRLRRLL 0 hit with left | right
  · exact areaR03RLRLRRLLL p w left
  · exact areaR03RLRLRRLLR p w right

def boxR03RLRLRRLR : Box := [(7074237752028440,8253277377366513),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03RLRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 4 true (.side 7 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR03RLRLRRLR : EfficientHigh.check ruleR03RLRLRRLR boxR03RLRLRRLR = true := by decide +kernel

theorem areaR03RLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLRRLR boxR03RLRLRRLR).symm.trans geometryR03RLRLRRLR) hit

theorem areaR03RLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRLRRL 8 hit with left | right
  · exact areaR03RLRLRRLL p w left
  · exact areaR03RLRLRRLR p w right

def boxR03RLRLRRR : Box := [(7074237752028440,8253277377366513),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8341792409797000,8610882487532388),(-13598483966856393,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RLRLRRR : FullHigh.Rule := .corner [⟨⟨62058303495495168,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9999290542432768,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RLRLRRR : EfficientHigh.check ruleR03RLRLRRR boxR03RLRLRRR = true := by decide +kernel

theorem areaR03RLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRLRRR boxR03RLRLRRR).symm.trans geometryR03RLRLRRR) hit

theorem areaR03RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRLRR 6 hit with left | right
  · exact areaR03RLRLRRL p w left
  · exact areaR03RLRLRRR p w right

theorem areaR03RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRLR 4 hit with left | right
  · exact areaR03RLRLRL p w left
  · exact areaR03RLRLRR p w right

theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLRL 1 hit with left | right
  · exact areaR03RLRLL p w left
  · exact areaR03RLRLR p w right

def boxR03RLRR : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLRR : EfficientHigh.check ruleR03RLRR boxR03RLRR = true := by decide +kernel

theorem areaR03RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRR boxR03RLRR).symm.trans geometryR03RLRR) hit

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLR 7 hit with left | right
  · exact areaR03RLRL p w left
  · exact areaR03RLRR p w right

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(8253277377366513,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨62058303495495168,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9999290542432768,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (270,8055,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,7305375424670528)]

def boxR04L : Box := [(7074237752028440,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,7305375424670528)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨62058303495495168,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9999290542432768,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(7074237752028440,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,7305375424670528)]

def boxR04RL : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,7305375424670528)]

def boxR04RLL : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,7305375424670528)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨62058303495495168,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9999290542432768,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,7305375424670528)]

def boxR04RLRL : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,7305375424670528)]

def ruleR04RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR04RLRL : EfficientHigh.check ruleR04RLRL boxR04RLRL = true := by decide +kernel

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRL boxR04RLRL).symm.trans geometryR04RLRL) hit

def boxR04RLRR : Box := [(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,7305375424670528)]

def ruleR04RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RLRR : EfficientHigh.check ruleR04RLRR boxR04RLRR = true := by decide +kernel

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRR boxR04RLRR).symm.trans geometryR04RLRR) hit

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 7 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(8253277377366513,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,7305375424670528)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨62058303495495168,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9999290542432768,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (270,8055,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-768210333493992),(4305441243766194,6826374730031223)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨16627114274313728,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨55430479763614208,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (270,8055,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-804388289732614),(4305441243766194,6849559260912926)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨7254704105801216,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨18345504982984704,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨46457384949142016,[7, 0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (270,8058,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨29948331599114752,[7, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨42109262438813184,[11, 4, 7, 0, 2, 10, 1]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,1) .done .done)) .done)

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (270,8109,7,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10225422953944710),(-15857913598886346,-13598483966856393),(11361615567519712,12693056879051765),(-5439393586742557,-3177195862237635),(4305441243766194,5546159162100734)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (270,8109,16,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,5733227881982599)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (270,8122,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(125567720098504814,126009859958006591),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9043920525238661),(-19037877553598949,-17678029156913310),(9149479135896701,9687242798473936),(-5439393586742557,-3961871355969294),(2152720621883097,2912519672425042)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (270,8123,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR11L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨64367474805394944,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7690119232532992,[7, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨64367474805394944,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7690119232532992,[7, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨10262108763712512,[7, 2, 9, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨21361750752485120,[7, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨27607696749421568,[7, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨12826037772308736,[7, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (270,8130,9,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR12L : Box := [(0,4716158501352293),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR12LL : Box := [(0,4716158501352293),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR12LLL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨25319749035489536,[6, 4, 7, 2, 8, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14645309025504000,[6, 4, 7, 2, 8, 3, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12551271905000448,[6, 4, 7, 2, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10525120461040640,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4680021034372608,[6, 4, 7, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3524422736542720,[7, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨811699839977984,[7, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩] (.branch (0,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done))

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit

def boxR12LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨16207425744180480,[6, 4, 7, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨47698470572214272,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨8151697721533184,[0, 9, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 0 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-3399620991714099,-2719696793371279),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨25319749035489536,[6, 4, 7, 2, 8, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14645309025504000,[6, 4, 7, 2, 8, 3, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12551271905000448,[6, 4, 7, 2, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10525120461040640,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4680021034372608,[6, 4, 7, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3524422736542720,[7, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨811699839977984,[7, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR12RL : Box := [(0,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR12RLL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR12RLLL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,1076360310941548)]

def ruleR12RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RLLL : EfficientHigh.check ruleR12RLLL boxR12RLLL = true := by decide +kernel

theorem areaR12RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLLL boxR12RLLL).symm.trans geometryR12RLLL) hit

def boxR12RLLR : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(1076360310941548,2152720621883097)]

def ruleR12RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR12RLLR : EfficientHigh.check ruleR12RLLR boxR12RLLR = true := by decide +kernel

theorem areaR12RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLLR boxR12RLLR).symm.trans geometryR12RLLR) hit

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLL 8 hit with left | right
  · exact areaR12RLLL p w left
  · exact areaR12RLLR p w right

def boxR12RLR : Box := [(2358079250676146,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR12RLRL : Box := [(2358079250676146,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,1076360310941548)]

def ruleR12RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRL : EfficientHigh.check ruleR12RLRL boxR12RLRL = true := by decide +kernel

theorem areaR12RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRL boxR12RLRL).symm.trans geometryR12RLRL) hit

def boxR12RLRR : Box := [(2358079250676146,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(1076360310941548,2152720621883097)]

def ruleR12RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR12RLRR : EfficientHigh.check ruleR12RLRR boxR12RLRR = true := by decide +kernel

theorem areaR12RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRR boxR12RLRR).symm.trans geometryR12RLRR) hit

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

def boxR12RR : Box := [(0,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-3399620991714099,-2719696793371279),(0,2152720621883097)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨25319749035489536,[6, 4, 7, 2, 8, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14645309025504000,[6, 4, 7, 2, 8, 3, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12551271905000448,[6, 4, 7, 2, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10525120461040640,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4680021034372608,[6, 4, 7, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3524422736542720,[7, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨811699839977984,[7, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩] (.branch (0,0) .done (.branch (1,3) .done (.branch (2,0) (.branch (0,3) .done .done) .done)))

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (270,8132,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR13L : Box := [(0,4716158501352293),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR13LL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨25319749035489536,[6, 4, 7, 2, 8, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14645309025504000,[6, 4, 7, 2, 8, 3, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12551271905000448,[6, 4, 7, 2, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10525120461040640,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4680021034372608,[6, 4, 7, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3524422736542720,[7, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨811699839977984,[7, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩] (.branch (0,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done))

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨23463469932421632,[7, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨37477228583299840,[7, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨11116895522206464,[0, 9, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 0 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR13RL : Box := [(0,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR13RLL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR13RLLL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,1076360310941548)]

def ruleR13RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RLLL : EfficientHigh.check ruleR13RLLL boxR13RLLL = true := by decide +kernel

theorem areaR13RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLL boxR13RLLL).symm.trans geometryR13RLLL) hit

def boxR13RLLR : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(1076360310941548,2152720621883097)]

def ruleR13RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR13RLLR : EfficientHigh.check ruleR13RLLR boxR13RLLR = true := by decide +kernel

theorem areaR13RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLR boxR13RLLR).symm.trans geometryR13RLLR) hit

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLL 8 hit with left | right
  · exact areaR13RLLL p w left
  · exact areaR13RLLR p w right

def boxR13RLR : Box := [(2358079250676146,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,2152720621883097)]

def boxR13RLRL : Box := [(2358079250676146,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(0,1076360310941548)]

def ruleR13RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRL : EfficientHigh.check ruleR13RLRL boxR13RLRL = true := by decide +kernel

theorem areaR13RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRL boxR13RLRL).symm.trans geometryR13RLRL) hit

def boxR13RLRR : Box := [(2358079250676146,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-3399620991714099),(1076360310941548,2152720621883097)]

def ruleR13RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RLRR : EfficientHigh.check ruleR13RLRR boxR13RLRR = true := by decide +kernel

theorem areaR13RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRR boxR13RLRR).symm.trans geometryR13RLRR) hit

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

def boxR13RR : Box := [(0,4716158501352293),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-3399620991714099,-2719696793371279),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨25319749035489536,[6, 4, 7, 2, 8, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14645309025504000,[6, 4, 7, 2, 8, 3, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12551271905000448,[6, 4, 7, 2, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10525120461040640,[1, 6, 4, 7, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4680021034372608,[6, 4, 7, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3524422736542720,[7, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨811699839977984,[7, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩] (.branch (0,0) .done (.branch (1,3) .done (.branch (2,0) (.branch (0,3) (.branch (0,2) (.branch (1,0) .done .done) .done) .done) .done)))

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (270,8132,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19717801751941769,-19377839652770359),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨51174704228713728,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20882889809214208,[7, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19377839652770359,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19377839652770359,-19207858603184654),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨51174704228713728,[7, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20882889809214208,[7, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit

def boxR14RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨5333140733406464,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨49851629074947584,[7, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨16872824229573888,[7, 2, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (270,8133,8,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR15L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19717801751941769),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨42184493910154240,[5, 1, 6, 4, 7, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17487594509126656,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12385505618647040,[7, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19717801751941769,-19377839652770359),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨42184493910154240,[5, 1, 6, 4, 7, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17487594509126656,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12385505618647040,[7, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19377839652770359,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19377839652770359,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨46022465785684992,[6, 4, 7, 2, 5, 1]⟩,.terminal⟩,⟨⟨25826968212005632,[6, 4, 7, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨208160040237312,[6, 4, 2, 9, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit

def boxR15RRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19377839652770359,-19037877553598949),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨42184493910154240,[5, 1, 6, 4, 7, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17487594509126656,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12385505618647040,[7, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (270,8137,19,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0270B005
