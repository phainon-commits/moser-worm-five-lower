import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B100
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (880,11758,21,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11758,21,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (880,11758,22,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11758,22,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (880,11758,23,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11758,23,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (880,11758,24,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11758,24,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR00RLL : native3View.lookup (880,11758,25,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11758,25,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (880,11758,26,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11758,26,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,11758,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (880,11758,27,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11758,27,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 1, 11, 8, 4, 5]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,11758,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (880,11758,28,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11758,28,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 11, 8, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (880,11758,29,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11758,29,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,0) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,11758,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR03L : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (880,11760,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11760,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (880,11760,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11760,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (0,0) (.branch (2,0) .done (.branch (0,1) .done .done)) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,11760,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (880,11760,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11760,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LLR : native3View.lookup (880,11760,3,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11760,3,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (880,11760,4,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11760,4,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (880,11760,5,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11760,5,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (0,1) .done .done) .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (880,11760,6,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11760,6,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,0) .done .done) .done)

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,11760,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,11760,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (880,11760,7,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11760,7,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 5]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (880,11760,8,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11760,8,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,11760,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR07L : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (880,11761,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11761,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (880,11761,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11761,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,11761,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (880,11761,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11761,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (880,11761,3,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11761,3,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (880,11761,4,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11761,4,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (880,11761,5,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11761,5,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RL : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,11761,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (880,11761,6,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11761,6,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (880,11761,7,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11761,7,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 5]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,11761,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨42353192227916288,[10, 1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9471837879923456,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10970940570400768,[7, 3, 4, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨9261623359687424,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RLL : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (880,11762,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11762,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (880,11762,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11762,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,11762,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR11L : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,11765,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (880,11765,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11765,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (880,11765,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11765,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12RL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12RLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (880,11765,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11765,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (880,11765,3,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11765,3,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,11765,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,11765,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,11765,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (880,11765,4,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11765,4,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 5]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR15RLL : native3View.lookup (880,11765,5,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11765,5,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,11765,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B100
