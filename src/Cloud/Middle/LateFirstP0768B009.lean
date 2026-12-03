import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR00RL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR00RRL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR00RRRL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR00RRRLL : Box := [(61310060517579817,63668139768255964),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR00RRRLL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLL : EfficientHigh.check ruleR00RRRLL boxR00RRRLL = true := by decide +kernel

theorem areaR00RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLL boxR00RRRLL).symm.trans geometryR00RRRLL) hit

def boxR00RRRLR : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR00RRRLRL : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR00RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 0, 9, 2]⟩,.terminal⟩] (.branch (0,1) (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)

theorem geometryR00RRRLRL : EfficientHigh.check ruleR00RRRLRL boxR00RRRLRL = true := by decide +kernel

theorem areaR00RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRL boxR00RRRLRL).symm.trans geometryR00RRRLRL) hit

def boxR00RRRLRR : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR00RRRLRR : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLRR : EfficientHigh.check ruleR00RRRLRR boxR00RRRLRR = true := by decide +kernel

theorem areaR00RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRR boxR00RRRLRR).symm.trans geometryR00RRRLRR) hit

theorem areaR00RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLR 2 hit with left | right
  · exact areaR00RRRLRL p w left
  · exact areaR00RRRLRR p w right

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRL 0 hit with left | right
  · exact areaR00RRRLL p w left
  · exact areaR00RRRLR p w right

def boxR00RRRR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 5 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (768,19076,11,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR01RRL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR01RRRL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR01RRRLL : Box := [(61310060517579817,63668139768255964),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR01RRRLL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLL : EfficientHigh.check ruleR01RRRLL boxR01RRRLL = true := by decide +kernel

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLL boxR01RRRLL).symm.trans geometryR01RRRLL) hit

def boxR01RRRLR : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR01RRRLRL : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR01RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RRRLRL : EfficientHigh.check ruleR01RRRLRL boxR01RRRLRL = true := by decide +kernel

theorem areaR01RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRL boxR01RRRLRL).symm.trans geometryR01RRRLRL) hit

def boxR01RRRLRR : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR01RRRLRR : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLRR : EfficientHigh.check ruleR01RRRLRR boxR01RRRLRR = true := by decide +kernel

theorem areaR01RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRR boxR01RRRLRR).symm.trans geometryR01RRRLRR) hit

theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLR 2 hit with left | right
  · exact areaR01RRRLRL p w left
  · exact areaR01RRRLRR p w right

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 0 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right

def boxR01RRRR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 5 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (768,19076,12,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530362834820018,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,19076,13,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15383953332949994,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (768,19076,14,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17137164315632667,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17137164315632667,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17137164315632667,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17137164315632667,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17137164315632667,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR04RRL : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17137164315632667,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17137164315632667,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR04RRRL : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17137164315632667,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR04RRRL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRL : EfficientHigh.check ruleR04RRRL boxR04RRRL = true := by decide +kernel

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRL boxR04RRRL).symm.trans geometryR04RRRL) hit

def boxR04RRRR : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17137164315632667,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR04RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR04RRRR : EfficientHigh.check ruleR04RRRR boxR04RRRR = true := by decide +kernel

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRR boxR04RRRR).symm.trans geometryR04RRRR) hit

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 3 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (768,19076,15,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15765582600765847,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15765582600765847,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15765582600765847,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR05RL : Box := [(56593902016227524,61310060517579817),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15765582600765847,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15765582600765847,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR05RRL : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15765582600765847,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15765582600765847,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR05RRRL : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15765582600765847,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15765582600765847,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR05RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR05RRRR : EfficientHigh.check ruleR05RRRR boxR05RRRR = true := by decide +kernel

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRR boxR05RRRR).symm.trans geometryR05RRRR) hit

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 3 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (768,19076,16,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-7099076694667761,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,19076,17,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR07RRL : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR07RRRL : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR07RRRLL : Box := [(61310060517579817,63668139768255964),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR07RRRLL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRLL : EfficientHigh.check ruleR07RRRLL boxR07RRRLL = true := by decide +kernel

theorem areaR07RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRLL boxR07RRRLL).symm.trans geometryR07RRRLL) hit

def boxR07RRRLR : Box := [(63668139768255964,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR07RRRLRL : Box := [(63668139768255964,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR07RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 0, 9, 2]⟩,.terminal⟩] (.branch (0,1) (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)

theorem geometryR07RRRLRL : EfficientHigh.check ruleR07RRRLRL boxR07RRRLRL = true := by decide +kernel

theorem areaR07RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRLRL boxR07RRRLRL).symm.trans geometryR07RRRLRL) hit

def boxR07RRRLRR : Box := [(63668139768255964,66026219018932111),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR07RRRLRR : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRLRR : EfficientHigh.check ruleR07RRRLRR boxR07RRRLRR = true := by decide +kernel

theorem areaR07RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRLRR boxR07RRRLRR).symm.trans geometryR07RRRLRR) hit

theorem areaR07RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRLR 2 hit with left | right
  · exact areaR07RRRLRL p w left
  · exact areaR07RRRLRR p w right

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRL 0 hit with left | right
  · exact areaR07RRRLL p w left
  · exact areaR07RRRLR p w right

def boxR07RRRR : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR07RRRRL : Box := [(61310060517579817,63668139768255964),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR07RRRRL : FullHigh.Rule := .corner [⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRL : EfficientHigh.check ruleR07RRRRL boxR07RRRRL = true := by decide +kernel

theorem areaR07RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRL boxR07RRRRL).symm.trans geometryR07RRRRL) hit

def boxR07RRRRR : Box := [(63668139768255964,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-16991850809767961,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR07RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRR : EfficientHigh.check ruleR07RRRRR boxR07RRRRR = true := by decide +kernel

theorem areaR07RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRR boxR07RRRRR).symm.trans geometryR07RRRRR) hit

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRR 0 hit with left | right
  · exact areaR07RRRRL p w left
  · exact areaR07RRRRR p w right

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 5 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (768,19076,18,0) = some boxR07 := by native_decide

def boxR08 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-13454503886769358,-12916323731298583),(-10878787173485114,-8159090380113836),(-12608272472754858,-9327508230606508),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,19105,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(56593902016227524,57772941641565597),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-15069044353181680,-13992684042240132),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-13992684042240132,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-13992684042240132,-13454503886769358),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RRLL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-13992684042240132,-13454503886769358),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RRLLL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-13992684042240132,-13454503886769358),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLL : EfficientHigh.check ruleR09RRLLL boxR09RRLLL = true := by decide +kernel

theorem areaR09RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLL boxR09RRLLL).symm.trans geometryR09RRLLL) hit

def boxR09RRLLR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-13992684042240132,-13454503886769358),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLR : EfficientHigh.check ruleR09RRLLR boxR09RRLLR = true := by decide +kernel

theorem areaR09RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLR boxR09RRLLR).symm.trans geometryR09RRLLR) hit

theorem areaR09RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLL 6 hit with left | right
  · exact areaR09RRLLL p w left
  · exact areaR09RRLLR p w right

def boxR09RRLR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-13992684042240132,-13454503886769358),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLR : EfficientHigh.check ruleR09RRLR boxR09RRLR = true := by decide +kernel

theorem areaR09RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLR boxR09RRLR).symm.trans geometryR09RRLR) hit

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRL 5 hit with left | right
  · exact areaR09RRLL p w left
  · exact areaR09RRLR p w right

def boxR09RRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-13454503886769358,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RRRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-13454503886769358,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RRRLL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-13454503886769358,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)))

theorem geometryR09RRRLL : EfficientHigh.check ruleR09RRRLL boxR09RRRLL = true := by decide +kernel

theorem areaR09RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLL boxR09RRRLL).symm.trans geometryR09RRRLL) hit

def boxR09RRRLR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-13454503886769358,-12916323731298583),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLR : EfficientHigh.check ruleR09RRRLR boxR09RRRLR = true := by decide +kernel

theorem areaR09RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLR boxR09RRRLR).symm.trans geometryR09RRRLR) hit

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRL 6 hit with left | right
  · exact areaR09RRRLL p w left
  · exact areaR09RRRLR p w right

def boxR09RRRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-13454503886769358,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRR : EfficientHigh.check ruleR09RRRR boxR09RRRR = true := by decide +kernel

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRR boxR09RRRR).symm.trans geometryR09RRRR) hit

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 5 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (768,19113,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-11148597466872910,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-11148597466872910,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-11148597466872910,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-11148597466872910,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-11148597466872910,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit

def boxR10RLR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-11148597466872910,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RLRL : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-11148597466872910,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLRL : EfficientHigh.check ruleR10RLRL boxR10RLRL = true := by decide +kernel

theorem areaR10RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRL boxR10RLRL).symm.trans geometryR10RLRL) hit

def boxR10RLRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-11148597466872910,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RLRRL : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-12238635570170754),(-11148597466872910,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RLRRLL : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-12238635570170754),(-11148597466872910,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10RLRRLL : EfficientHigh.check ruleR10RLRRLL boxR10RLRRLL = true := by decide +kernel

theorem areaR10RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRLL boxR10RLRRLL).symm.trans geometryR10RLRRLL) hit

def boxR10RLRRLR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-13598483966856393,-12238635570170754),(-11148597466872910,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10RLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10RLRRLR : EfficientHigh.check ruleR10RLRRLR boxR10RLRRLR = true := by decide +kernel

theorem areaR10RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRLR boxR10RLRRLR).symm.trans geometryR10RLRRLR) hit

theorem areaR10RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRRL 7 hit with left | right
  · exact areaR10RLRRLL p w left
  · exact areaR10RLRRLR p w right

def boxR10RLRRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-12238635570170754,-10878787173485114),(-11148597466872910,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RLRRRL : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-12238635570170754,-10878787173485114),(-11148597466872910,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10RLRRRL : EfficientHigh.check ruleR10RLRRRL boxR10RLRRRL = true := by decide +kernel

theorem areaR10RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRL boxR10RLRRRL).symm.trans geometryR10RLRRRL) hit

def boxR10RLRRRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10494513031680099),(-12238635570170754,-10878787173485114),(-11148597466872910,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLRRRR : EfficientHigh.check ruleR10RLRRRR boxR10RLRRRR = true := by decide +kernel

theorem areaR10RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRR boxR10RLRRRR).symm.trans geometryR10RLRRRR) hit

theorem areaR10RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRRR 7 hit with left | right
  · exact areaR10RLRRRL p w left
  · exact areaR10RLRRRR p w right

theorem areaR10RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRR 5 hit with left | right
  · exact areaR10RLRRL p w left
  · exact areaR10RLRRR p w right

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLR 2 hit with left | right
  · exact areaR10RLRL p w left
  · exact areaR10RLRR p w right

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10494513031680099,-10225422953944712),(-13598483966856393,-10878787173485114),(-11148597466872910,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done))))

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (768,19134,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLLL : EfficientHigh.check ruleR11RLLL boxR11RLLL = true := by decide +kernel

theorem areaR11RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLL boxR11RLLL).symm.trans geometryR11RLLL) hit

def boxR11RLLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLLRLL : Box := [(57772941641565597,58362461454234633),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLLRLL : EfficientHigh.check ruleR11RLLRLL boxR11RLLRLL = true := by decide +kernel

theorem areaR11RLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLL boxR11RLLRLL).symm.trans geometryR11RLLRLL) hit

def boxR11RLLRLR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLLRLRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLLRLRLL : Box := [(58362461454234633,58951981266903670),(360786125353450453,364323244229464673),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLLRLRLL : EfficientHigh.check ruleR11RLLRLRLL boxR11RLLRLRLL = true := by decide +kernel

theorem areaR11RLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRLL boxR11RLLRLRLL).symm.trans geometryR11RLLRLRLL) hit

def boxR11RLLRLRLR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLLRLRLRL : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RLLRLRLRL : EfficientHigh.check ruleR11RLLRLRLRL boxR11RLLRLRLRL = true := by decide +kernel

theorem areaR11RLLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRLRL boxR11RLLRLRLRL).symm.trans geometryR11RLLRLRLRL) hit

def boxR11RLLRLRLRR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLLRLRLRRL : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLLRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLLRLRLRRL : EfficientHigh.check ruleR11RLLRLRLRRL boxR11RLLRLRLRRL = true := by decide +kernel

theorem areaR11RLLRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRLRRL boxR11RLLRLRLRRL).symm.trans geometryR11RLLRLRLRRL) hit

def boxR11RLLRLRLRRR : Box := [(58362461454234633,58951981266903670),(364323244229464673,367860363105478894),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-10494513031680099),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLLRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLLRLRLRRR : EfficientHigh.check ruleR11RLLRLRLRRR boxR11RLLRLRLRRR = true := by decide +kernel

theorem areaR11RLLRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRLRRR boxR11RLLRLRLRRR).symm.trans geometryR11RLLRLRLRRR) hit

theorem areaR11RLLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRLRLRR 3 hit with left | right
  · exact areaR11RLLRLRLRRL p w left
  · exact areaR11RLLRLRLRRR p w right

theorem areaR11RLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRLRLR 2 hit with left | right
  · exact areaR11RLLRLRLRL p w left
  · exact areaR11RLLRLRLRR p w right

theorem areaR11RLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRLRL 1 hit with left | right
  · exact areaR11RLLRLRLL p w left
  · exact areaR11RLLRLRLR p w right

def boxR11RLLRLRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10494513031680099,-10225422953944712),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLLRLRR : EfficientHigh.check ruleR11RLLRLRR boxR11RLLRLRR = true := by decide +kernel

theorem areaR11RLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRLRR boxR11RLLRLRR).symm.trans geometryR11RLLRLRR) hit

theorem areaR11RLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRLR 4 hit with left | right
  · exact areaR11RLLRLRL p w left
  · exact areaR11RLLRLRR p w right

theorem areaR11RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLRL 0 hit with left | right
  · exact areaR11RLLRLL p w left
  · exact areaR11RLLRLR p w right

def boxR11RLLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RLLRR : EfficientHigh.check ruleR11RLLRR boxR11RLLRR = true := by decide +kernel

theorem areaR11RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRR boxR11RLLRR).symm.trans geometryR11RLLRR) hit

theorem areaR11RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLR 6 hit with left | right
  · exact areaR11RLLRL p w left
  · exact areaR11RLLRR p w right

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLL 5 hit with left | right
  · exact areaR11RLLL p w left
  · exact areaR11RLLR p w right

def boxR11RLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10225422953944712,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10225422953944712,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRL : EfficientHigh.check ruleR11RLRL boxR11RLRL = true := by decide +kernel

theorem areaR11RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRL boxR11RLRL).symm.trans geometryR11RLRL) hit

def boxR11RLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10225422953944712,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLRRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10225422953944712,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRRL : EfficientHigh.check ruleR11RLRRL boxR11RLRRL = true := by decide +kernel

theorem areaR11RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRRL boxR11RLRRL).symm.trans geometryR11RLRRL) hit

def boxR11RLRRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10225422953944712,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RLRRR : EfficientHigh.check ruleR11RLRRR boxR11RLRRR = true := by decide +kernel

theorem areaR11RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRRR boxR11RLRRR).symm.trans geometryR11RLRRR) hit

theorem areaR11RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRR 6 hit with left | right
  · exact areaR11RLRRL p w left
  · exact areaR11RLRRR p w right

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLR 5 hit with left | right
  · exact areaR11RLRL p w left
  · exact areaR11RLRR p w right

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RRLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLL : EfficientHigh.check ruleR11RRLL boxR11RRLL = true := by decide +kernel

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLL boxR11RRLL).symm.trans geometryR11RRLL) hit

def boxR11RRLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RRLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLRL : EfficientHigh.check ruleR11RRLRL boxR11RRLRL = true := by decide +kernel

theorem areaR11RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRL boxR11RRLRL).symm.trans geometryR11RRLRL) hit

def boxR11RRLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RRLRR : EfficientHigh.check ruleR11RRLRR boxR11RRLRR = true := by decide +kernel

theorem areaR11RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRR boxR11RRLRR).symm.trans geometryR11RRLRR) hit

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLR 6 hit with left | right
  · exact areaR11RRLRL p w left
  · exact areaR11RRLRR p w right

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 5 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RRRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done))) .done)

theorem geometryR11RRRL : EfficientHigh.check ruleR11RRRL boxR11RRRL = true := by decide +kernel

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRL boxR11RRRL).symm.trans geometryR11RRRL) hit

def boxR11RRRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RRRRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRRL : EfficientHigh.check ruleR11RRRRL boxR11RRRRL = true := by decide +kernel

theorem areaR11RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRL boxR11RRRRL).symm.trans geometryR11RRRRL) hit

def boxR11RRRRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRRR : EfficientHigh.check ruleR11RRRRR boxR11RRRRR = true := by decide +kernel

theorem areaR11RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRR boxR11RRRRR).symm.trans geometryR11RRRRR) hit

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRR 6 hit with left | right
  · exact areaR11RRRRL p w left
  · exact areaR11RRRRR p w right

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 5 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (768,19134,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-10878787173485114,-8159090380113836),(-8610882487532389,-6274179372520071),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,19186,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10225422953944712,-9687242798473938),(-10878787173485114,-8159090380113836),(-8610882487532389,-6673150741493031),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,19186,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10410123861286490,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10410123861286490,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10410123861286490,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10410123861286490,-9510503174409440),(-10878787173485114,-5439393586742557),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9510503174409440,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9510503174409440,-9060692830970915),(-10878787173485114,-5439393586742557),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit

def boxR14RRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9060692830970915,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RRRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9060692830970915,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RRRLL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9060692830970915,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRLL : EfficientHigh.check ruleR14RRRLL boxR14RRRLL = true := by decide +kernel

theorem areaR14RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLL boxR14RRRLL).symm.trans geometryR14RRRLL) hit

def boxR14RRRLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9060692830970915,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RRRLRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9060692830970915,-8835787659251652),(-10878787173485114,-8159090380113836),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done)

theorem geometryR14RRRLRL : EfficientHigh.check ruleR14RRRLRL boxR14RRRLRL = true := by decide +kernel

theorem areaR14RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRL boxR14RRRLRL).symm.trans geometryR14RRRLRL) hit

def boxR14RRRLRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8835787659251652,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RRRLRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8835787659251652,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RRRLRRLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8835787659251652,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRLRRLL : EfficientHigh.check ruleR14RRRLRRLL boxR14RRRLRRLL = true := by decide +kernel

theorem areaR14RRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRRLL boxR14RRRLRRLL).symm.trans geometryR14RRRLRRLL) hit

def boxR14RRRLRRLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8835787659251652,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRLRRLR : EfficientHigh.check ruleR14RRRLRRLR boxR14RRRLRRLR = true := by decide +kernel

theorem areaR14RRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRRLR boxR14RRRLRRLR).symm.trans geometryR14RRRLRRLR) hit

theorem areaR14RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLRRL 2 hit with left | right
  · exact areaR14RRRLRRLL p w left
  · exact areaR14RRRLRRLR p w right

def boxR14RRRLRRR : Box := [(58362461454234633,58951981266903670),(350174768725407793,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8835787659251652,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRLRRR : EfficientHigh.check ruleR14RRRLRRR boxR14RRRLRRR = true := by decide +kernel

theorem areaR14RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRRR boxR14RRRLRRR).symm.trans geometryR14RRRLRRR) hit

theorem areaR14RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLRR 1 hit with left | right
  · exact areaR14RRRLRRL p w left
  · exact areaR14RRRLRRR p w right

theorem areaR14RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLR 4 hit with left | right
  · exact areaR14RRRLRL p w left
  · exact areaR14RRRLRR p w right

theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRL 0 hit with left | right
  · exact areaR14RRRLL p w left
  · exact areaR14RRRLR p w right

def boxR14RRRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9060692830970915,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5669343780836392),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRR : EfficientHigh.check ruleR14RRRR boxR14RRRR = true := by decide +kernel

theorem areaR14RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRR boxR14RRRR).symm.trans geometryR14RRRR) hit

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRR 5 hit with left | right
  · exact areaR14RRRL p w left
  · exact areaR14RRRR p w right

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (768,19186,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12378143575827809,-11839963420357035),(-16318180760227671,-13598483966856393),(-15670888834136844,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,19194,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B009
