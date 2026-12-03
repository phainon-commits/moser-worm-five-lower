import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0394B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,538180155470774),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,5924167535816181)]

def boxR00L : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,269090077735387),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,5924167535816181)]

def boxR00LL : Box := [(58362461454234633,58951981266903670),(141484755040568805,145021873916583025),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,269090077735387),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,5924167535816181)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 12, 1, 10, 4, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(58362461454234633,58951981266903670),(145021873916583025,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,269090077735387),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,5924167535816181)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 10, 4, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(269090077735387,538180155470774),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,5924167535816181)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (394,564,0,0) = some boxR00 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0394B000
