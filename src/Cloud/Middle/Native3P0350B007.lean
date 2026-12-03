import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0350B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨31349390083832832,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨1746452037253376,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨32878536249457408,[0, 3, 10, 11, 4]⟩,.terminal⟩,⟨⟨6083215667384320,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (0,3) (.branch (0,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,9432317002704587),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def boxR00RL : Box := [(0,9432317002704587),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(8159090380113834,10878787173485113),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,9432317002704587),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def boxR00RRL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (1,1) .done .done)) .done)

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

theorem exactR00RRR : native3View.lookup (350,1119,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,1119,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (350,1119,0,0) = some boxR00 := by native_decide
end FifthStrict.CloudMiddle.Native3P0350B007
