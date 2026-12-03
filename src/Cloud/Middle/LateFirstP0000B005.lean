import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0000B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11365936861434168,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (0,7945,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(42445426512170641,56593902016227522),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11540901346669541,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 5, 1, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (0,8233,7,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (0,8524,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-354747461784063),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR03L : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-354747461784063),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-354747461784063),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR03RL : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-354747461784063),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-354747461784063),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR03RRL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-354747461784063),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-354747461784063),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR03RRRL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-354747461784063),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := by decide +kernel

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit

def boxR03RRRR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-354747461784063),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR03RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03RRRR : EfficientHigh.check ruleR03RRRR boxR03RRRR = true := by decide +kernel

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRR boxR03RRRR).symm.trans geometryR03RRRR) hit

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 3 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (0,8524,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15788779381438537,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15788779381438537,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15788779381438537,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15788779381438537,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15788779381438537,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR04RRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15788779381438537,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15788779381438537,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR04RRRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15788779381438537,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR04RRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRL : EfficientHigh.check ruleR04RRRL boxR04RRRL = true := by decide +kernel

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRL boxR04RRRL).symm.trans geometryR04RRRL) hit

def boxR04RRRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-15788779381438537,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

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

theorem source_R04 : stationaryView.lookup (0,8524,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR05RL : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR05RRL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR05RRRL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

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

theorem source_R05 : stationaryView.lookup (0,8524,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR06RL : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR06RRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR06RRRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 3 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (0,8524,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (0,8524,8,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-1975931638366683),(-10878787173485114,0),(-17195801182781031,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done) .done))

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (0,8524,9,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,0),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,0),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,0),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,0),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,0),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR09RRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,0),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,0),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR09RRRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,-5439393586742557),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR09RRRLL : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,-5439393586742557),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR09RRRLL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLL : EfficientHigh.check ruleR09RRRLL boxR09RRRLL = true := by decide +kernel

theorem areaR09RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLL boxR09RRRLL).symm.trans geometryR09RRRLL) hit

def boxR09RRRLR : Box := [(63668139768255964,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,-5439393586742557),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR09RRRLRL : Box := [(63668139768255964,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,-5439393586742557),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR09RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR09RRRLRL : EfficientHigh.check ruleR09RRRLRL boxR09RRRLRL = true := by decide +kernel

theorem areaR09RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRL boxR09RRRLRL).symm.trans geometryR09RRRLRL) hit

def boxR09RRRLRR : Box := [(63668139768255964,66026219018932111),(14148475504056880,28296951008113761),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-10878787173485114,-5439393586742557),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR09RRRLRR : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLRR : EfficientHigh.check ruleR09RRRLRR boxR09RRRLRR = true := by decide +kernel

theorem areaR09RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRR boxR09RRRLRR).symm.trans geometryR09RRRLRR) hit

theorem areaR09RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLR 2 hit with left | right
  · exact areaR09RRRLRL p w left
  · exact areaR09RRRLRR p w right

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRL 0 hit with left | right
  · exact areaR09RRRLL p w left
  · exact areaR09RRRLR p w right

def boxR09RRRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-547189516453336),(-5439393586742557,0),(-15870436488154198,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR09RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (0,8524,10,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530307350472609,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (0,8524,11,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14064527625223767,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14064527625223767,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14064527625223767,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14064527625223767,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14064527625223767,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR11RRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14064527625223767,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14064527625223767,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR11RRRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14064527625223767,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR11RRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRL : EfficientHigh.check ruleR11RRRL boxR11RRRL = true := by decide +kernel

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRL boxR11RRRL).symm.trans geometryR11RRRL) hit

def boxR11RRRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14064527625223767,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR11RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11RRRR : EfficientHigh.check ruleR11RRRR boxR11RRRR = true := by decide +kernel

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRR boxR11RRRR).symm.trans geometryR11RRRR) hit

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 3 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (0,8524,13,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR12L : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR12RL : Box := [(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR12RRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR12RRRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR12RRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRL : EfficientHigh.check ruleR12RRRL boxR12RRRL = true := by decide +kernel

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRL boxR12RRRL).symm.trans geometryR12RRRL) hit

def boxR12RRRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR12RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR12RRRR : EfficientHigh.check ruleR12RRRR boxR12RRRR = true := by decide +kernel

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRR boxR12RRRR).symm.trans geometryR12RRRR) hit

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 3 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (0,8524,15,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨31158108213027328,[10, 1, 4, 0, 9, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8958133063390208,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (0,8524,17,0) = some boxR13 := by native_decide

def boxR14 : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-10878787173485114,-9564450173049844),(-13992684042240132,-13454503886769358),(-12202532733973915,-10878787173485114),(-14188868768343735,-12916323731298583),(-2719696793371279,-1086725075267964),(-4064054068346659,-2870412096773038)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (0,8552,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10792738876988781),(-20728503993843890,-16318180760227671),(-12916323731298583,-10918210603759203),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (0,8569,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0000B005
