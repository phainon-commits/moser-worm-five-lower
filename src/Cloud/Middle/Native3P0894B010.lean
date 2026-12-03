import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0894B010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR00LL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨3811674579193600,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12432429638809856,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨30149039864203008,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨25664449955721472,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (894,2257,8,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2257,8,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (894,2257,9,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2257,9,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨3811674579193600,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12432429638809856,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨30149039864203008,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨25664449955721472,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR00RRL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00RRL : native3View.lookup (894,2257,10,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2257,10,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00RRR : native3View.lookup (894,2257,11,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2257,11,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (894,2257,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01LL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨3811674579193600,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12432429638809856,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨30149039864203008,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨25664449955721472,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01LRL : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 8, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done))

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01RL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨3811674579193600,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12432429638809856,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨30149039864203008,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨25664449955721472,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 8, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (894,2257,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨3811674579193600,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12432429638809856,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨30149039864203008,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨25664449955721472,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR02RRL : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02RRL : native3View.lookup (894,2257,12,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2257,12,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 4]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (894,2257,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(0,4305441243766194),(0,2719696793371278),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(14148475504056880,18864634005409174),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03RRL : Box := [(14148475504056880,18864634005409174),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (894,2304,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2304,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(14148475504056880,18864634005409174),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (894,2304,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR04LL : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(14148475504056880,18864634005409174),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (894,2304,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(11790396253380733,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR05RL : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR05RLL : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (894,2321,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (894,2353,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (894,2377,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,2152720621883097)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨13560268827768832,[0, 6, 1, 4]⟩,.terminal⟩,⟨⟨39892063476667648,[8, 5, 0, 9, 6, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13804403219836160,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨4800858513655296,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,2152720621883097)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨13560268827768832,[0, 6, 1, 4]⟩,.terminal⟩,⟨⟨39892063476667648,[8, 5, 0, 9, 6, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13804403219836160,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨4800858513655296,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,2152720621883097)]

def boxR08RRL : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(0,2719696793371278),(0,2152720621883097)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨13560268827768832,[0, 6, 1, 4]⟩,.terminal⟩,⟨⟨39892063476667648,[8, 5, 0, 9, 6, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13804403219836160,[0, 6, 1, 8, 4]⟩,.terminal⟩,⟨⟨4800858513655296,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(14148475504056880,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,2152720621883097)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (894,2382,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR09RL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR09RLL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (894,2446,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2446,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR09RLR : native3View.lookup (894,2446,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2446,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 8]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (894,2446,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨48182272977326848,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨246258451750656,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨20014974279956992,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3614088328893440,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10LRL : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,1) .done .done) .done)

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10RL : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨48182272977326848,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨246258451750656,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨20014974279956992,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3614088328893440,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10RRL : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR10RRL : native3View.lookup (894,2481,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2481,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR10RRR : native3View.lookup (894,2481,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2481,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (894,2481,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 0 4 true (.side 7 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (894,2481,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨48182272977326848,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨246258451750656,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨20014974279956992,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3614088328893440,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR12LRL : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (894,2481,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2481,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (894,2481,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2481,3,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨48182272977326848,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨246258451750656,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨20014974279956992,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3614088328893440,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR12RRL : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (894,2481,4,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2481,4,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (894,2481,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨48182272977326848,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨246258451750656,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨20014974279956992,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3614088328893440,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13LRL : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (894,2481,5,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2481,5,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 8, 4]⟩,(.cut 5 8 true (.side 11 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨48182272977326848,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨246258451750656,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨20014974279956992,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨3614088328893440,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13RRL : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR13RRL : native3View.lookup (894,2481,6,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2481,6,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR13RRR : native3View.lookup (894,2481,7,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2481,7,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (894,2481,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(8842797190035550,10611356628042660),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(8842797190035550,10611356628042660),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR14LL : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(8842797190035550,10611356628042660),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(8842797190035550,10611356628042660),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR14LRL : Box := [(9432317002704587,11790396253380733),(382008838609535774,385545957485549994),(8842797190035550,10611356628042660),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR14LRL : native3View.lookup (894,2506,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2506,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(9432317002704587,11790396253380733),(385545957485549994,389083076361564214),(8842797190035550,10611356628042660),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(8842797190035550,10611356628042660),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (894,2506,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨17799032655188224,[4, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23368611700777472,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨30889949681962240,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR15RRL : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR15RRR : native3View.lookup (894,2514,0,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(894,2514,0,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (894,2514,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0894B010
