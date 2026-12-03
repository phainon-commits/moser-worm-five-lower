import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0256B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR00RL : Box := [(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR00RRL : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR00RRRL : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 3 hit with left | right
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

theorem source_R00 : stationaryView.lookup (256,8951,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR01RRL : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR01RRRL : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR01RRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRL : EfficientHigh.check ruleR01RRRL boxR01RRRL = true := by decide +kernel

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRL boxR01RRRL).symm.trans geometryR01RRRL) hit

def boxR01RRRR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 3 hit with left | right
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

theorem source_R01 : stationaryView.lookup (256,8951,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR02RL : Box := [(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR02RRL : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR02RRRL : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR02RRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRL : EfficientHigh.check ruleR02RRRL boxR02RRRL = true := by decide +kernel

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRL boxR02RRRL).symm.trans geometryR02RRRL) hit

def boxR02RRRR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR02RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02RRRR : EfficientHigh.check ruleR02RRRR boxR02RRRR = true := by decide +kernel

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRR boxR02RRRR).symm.trans geometryR02RRRR) hit

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 3 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (256,8951,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15653009903904154,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done (.branch (0,2) .done .done)) .done)))

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (256,8951,7,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-16068952277424927,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done (.branch (0,2) (.branch (2,2) (.branch (0,1) .done .done) .done) .done)) .done)))

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (256,8951,8,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-13036079129133977,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (256,8951,9,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR06RL : Box := [(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR06RRL : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR06RRRL : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR06RRRLL : Box := [(61310060517579817,63668139768255964),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR06RRRLL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRLL : EfficientHigh.check ruleR06RRRLL boxR06RRRLL = true := by decide +kernel

theorem areaR06RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLL boxR06RRRLL).symm.trans geometryR06RRRLL) hit

def boxR06RRRLR : Box := [(63668139768255964,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR06RRRLRL : Box := [(63668139768255964,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR06RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 9, 2, 10]⟩,.terminal⟩] .done

theorem geometryR06RRRLRL : EfficientHigh.check ruleR06RRRLRL boxR06RRRLRL = true := by decide +kernel

theorem areaR06RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLRL boxR06RRRLRL).symm.trans geometryR06RRRLRL) hit

def boxR06RRRLRR : Box := [(63668139768255964,66026219018932111),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR06RRRLRR : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRLRR : EfficientHigh.check ruleR06RRRLRR boxR06RRRLRR = true := by decide +kernel

theorem areaR06RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLRR boxR06RRRLRR).symm.trans geometryR06RRRLRR) hit

theorem areaR06RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRLR 2 hit with left | right
  · exact areaR06RRRLRL p w left
  · exact areaR06RRRLRR p w right

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRL 0 hit with left | right
  · exact areaR06RRRLL p w left
  · exact areaR06RRRLR p w right

def boxR06RRRR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 5 hit with left | right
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

theorem source_R06 : stationaryView.lookup (256,8951,11,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (256,8951,12,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530285012618457,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (256,8951,13,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-16194564516503724,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-16194564516503724,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-16194564516503724,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-16194564516503724,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-16194564516503724,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR09RRL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-16194564516503724,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-16194564516503724,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR09RRRL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-16194564516503724,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR09RRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRL : EfficientHigh.check ruleR09RRRL boxR09RRRL = true := by decide +kernel

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRL boxR09RRRL).symm.trans geometryR09RRRL) hit

def boxR09RRRR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-16194564516503724,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR09RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09RRRR : EfficientHigh.check ruleR09RRRR boxR09RRRR = true := by decide +kernel

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRR boxR09RRRR).symm.trans geometryR09RRRR) hit

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 3 hit with left | right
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

theorem source_R09 : stationaryView.lookup (256,8951,14,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14395332510236848,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14395332510236848,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14395332510236848,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR10RL : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14395332510236848,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14395332510236848,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR10RRL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14395332510236848,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14395332510236848,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR10RRRL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14395332510236848,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR10RRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRL : EfficientHigh.check ruleR10RRRL boxR10RRRL = true := by decide +kernel

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRL boxR10RRRL).symm.trans geometryR10RRRL) hit

def boxR10RRRR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14395332510236848,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR10RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10RRRR : EfficientHigh.check ruleR10RRRR boxR10RRRR = true := by decide +kernel

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRR boxR10RRRR).symm.trans geometryR10RRRR) hit

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 3 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (256,8951,15,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (0,0) .done .done)))) .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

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

theorem source_R11 : stationaryView.lookup (256,8951,16,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (256,8951,17,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (256,8951,18,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR14L : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-5381801554707744)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR14RRRL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR14RRRLL : Box := [(61310060517579817,63668139768255964),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR14RRRLL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRLL : EfficientHigh.check ruleR14RRRLL boxR14RRRLL = true := by decide +kernel

theorem areaR14RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLL boxR14RRRLL).symm.trans geometryR14RRRLL) hit

def boxR14RRRLR : Box := [(63668139768255964,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR14RRRLRL : Box := [(63668139768255964,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR14RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 9, 2, 10]⟩,.terminal⟩] .done

theorem geometryR14RRRLRL : EfficientHigh.check ruleR14RRRLRL boxR14RRRLRL = true := by decide +kernel

theorem areaR14RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRL boxR14RRRLRL).symm.trans geometryR14RRRLRL) hit

def boxR14RRRLRR : Box := [(63668139768255964,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR14RRRLRR : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRLRR : EfficientHigh.check ruleR14RRRLRR boxR14RRRLRR = true := by decide +kernel

theorem areaR14RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRR boxR14RRRLRR).symm.trans geometryR14RRRLRR) hit

theorem areaR14RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLR 2 hit with left | right
  · exact areaR14RRRLRL p w left
  · exact areaR14RRRLRR p w right

theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRL 0 hit with left | right
  · exact areaR14RRRLL p w left
  · exact areaR14RRRLR p w right

def boxR14RRRR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR14RRRRL : Box := [(61310060517579817,63668139768255964),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR14RRRRL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRRL : EfficientHigh.check ruleR14RRRRL boxR14RRRRL = true := by decide +kernel

theorem areaR14RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRRL boxR14RRRRL).symm.trans geometryR14RRRRL) hit

def boxR14RRRRR : Box := [(63668139768255964,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def boxR14RRRRRL : Box := [(63668139768255964,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR14RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 0, 9, 2, 10]⟩,.terminal⟩] .done

theorem geometryR14RRRRRL : EfficientHigh.check ruleR14RRRRRL boxR14RRRRRL = true := by decide +kernel

theorem areaR14RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRRRL boxR14RRRRRL).symm.trans geometryR14RRRRRL) hit

def boxR14RRRRRR : Box := [(63668139768255964,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]

def ruleR14RRRRRR : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRRRR : EfficientHigh.check ruleR14RRRRRR boxR14RRRRRR = true := by decide +kernel

theorem areaR14RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRRRR boxR14RRRRRR).symm.trans geometryR14RRRRRR) hit

theorem areaR14RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRRR 2 hit with left | right
  · exact areaR14RRRRRL p w left
  · exact areaR14RRRRRR p w right

theorem areaR14RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRR 0 hit with left | right
  · exact areaR14RRRRL p w left
  · exact areaR14RRRRR p w right

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRR 5 hit with left | right
  · exact areaR14RRRL p w left
  · exact areaR14RRRR p w right

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (256,8951,19,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-166415572278713),(-10878787173485114,0),(-14201461553477803,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-166415572278713),(-10878787173485114,0),(-14201461553477803,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-166415572278713),(-10878787173485114,0),(-14201461553477803,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-166415572278713),(-10878787173485114,0),(-14201461553477803,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-166415572278713),(-10878787173485114,0),(-14201461553477803,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (256,8951,20,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0256B003
