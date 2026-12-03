import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0266B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(141484755040568805,142369034759572360),(0,7074237752028440),(-22437498545313047,-21757574346970227),(0,1076360310941548),(-19037877553598949,-16318180760227671),(-6475957929648839,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (266,683,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-6507253983891392,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2617006435243917)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 11, 3]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (266,683,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-20576857346039190,-16318180760227671),(-6185462062740575,-4552331457642406),(-2719696793371279,0),(0,2036410297618657)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 5, 1, 11, 3]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (266,683,5,0) = some boxR02 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0266B000
