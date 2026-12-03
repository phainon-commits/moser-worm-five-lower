import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0606B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR00LL : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR00LLL : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (606,328,8,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(606,328,8,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (606,328,9,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(606,328,9,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,9432317002704587),(268821034577080730,282969510081137611),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR00RL : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR00RLL : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR00RLL : native3View.lookup (606,328,10,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(606,328,10,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,9432317002704587),(254672559073023850,268821034577080730),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR00RLR : native3View.lookup (606,328,11,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(606,328,11,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,9432317002704587),(268821034577080730,282969510081137611),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR00RRL : Box := [(0,9432317002704587),(268821034577080730,282969510081137611),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR00RRL : native3View.lookup (606,328,12,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(606,328,12,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,9432317002704587),(268821034577080730,282969510081137611),(0,7074237752028440),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR00RRR : native3View.lookup (606,328,13,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(606,328,13,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (606,328,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def boxR01L : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨31349390083832832,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨1746452037253376,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨32878536249457408,[0, 3, 10, 11, 4]⟩,.terminal⟩,⟨⟨6083215667384320,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (0,3) (.branch (0,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 4, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (606,536,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨31349390083832832,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨1746452037253376,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨32878536249457408,[0, 3, 10, 11, 4]⟩,.terminal⟩,⟨⟨6083215667384320,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (0,3) (.branch (0,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(8159090380113834,10878787173485113),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 4, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (606,536,1,0) = some boxR02 := by native_decide
end FifthStrict.CloudMiddle.Native3P0606B001
