import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR00LL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 5, 6]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,0) .done .done))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 6]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (638,2914,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR01LL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 5, 6]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (638,2914,6,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2914,6,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 5, 6]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) .done (.branch (2,0) (.branch (2,3) (.branch (2,1) .done (.branch (0,3) .done .done)) .done) .done))

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 6]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (638,2914,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,5439393586742556),(0,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (638,2919,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,5439393586742556),(0,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR03RLL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 3, 5, 6]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (638,2919,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2919,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(0,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 3, 5, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (638,2919,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,5439393586742556),(0,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR04LL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR04LLL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 1, 8, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (638,2919,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2919,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR04RL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR04RLL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (638,2919,2,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2919,2,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (638,2919,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,5439393586742556),(0,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR05LL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 5, 6]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05LLR : native3View.lookup (638,2919,3,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2919,3,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR05RL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR05RLL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 5, 6]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (638,2919,4,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2919,4,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(17678029156913308,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (638,2919,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 5, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨4152147648271872,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨15455054978132992,[0, 3, 1, 5, 6]⟩,.terminal⟩,⟨⟨1200516994895616,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨51249874416627456,[0, 1, 5, 4, 6]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06RLR : native3View.lookup (638,2925,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2925,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨4152147648271872,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨15455054978132992,[0, 3, 1, 5, 6]⟩,.terminal⟩,⟨⟨1200516994895616,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨51249874416627456,[0, 1, 5, 4, 6]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (638,2925,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2925,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (638,2925,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨4152147648271872,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨15455054978132992,[0, 3, 1, 5, 6]⟩,.terminal⟩,⟨⟨1200516994895616,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨51249874416627456,[0, 1, 5, 4, 6]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR07RLR : native3View.lookup (638,2925,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2925,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,2358079250676146),(259978237387045180,260862517106048735),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 5, 4]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R07 : hybridView.lookup (638,2925,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,5439393586742556),(0,4305441243766194)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR08LL : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR08LLL : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 5, 6]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 6]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR08RL : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR08RLL : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 5, 6]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR08RLR : native3View.lookup (638,2939,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2939,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,17678029156913308),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 6]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (638,2939,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(0,3537118876014220),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (638,2948,0,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2948,0,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done .done))

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (638,2948,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR10LRL : native3View.lookup (638,2948,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2948,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (638,2948,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR11LLL : native3View.lookup (638,2948,2,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2948,2,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR11LLR : native3View.lookup (638,2948,3,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2948,3,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 6]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (638,2948,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(0,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR12RL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR12RLL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (638,2950,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(0,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR13LL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def boxR13LLL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 1, 8, 5, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13LLR : native3View.lookup (638,2950,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2950,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(0,2719696793371278),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13RL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13RLL : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (638,2950,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2950,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (638,2950,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,7074237752028440),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR14LLL : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨59963985106296064,[7, 1, 5, 4, 6, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12093608931631872,[0, 2, 3, 1, 5, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR14LLR : native3View.lookup (638,2959,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2959,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR14LRL : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨59963985106296064,[7, 1, 5, 4, 6, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12093608931631872,[0, 2, 3, 1, 5, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR14LRR : native3View.lookup (638,2959,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2959,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨59963985106296064,[7, 1, 5, 4, 6, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12093608931631872,[0, 2, 3, 1, 5, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (638,2959,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨59963985106296064,[7, 1, 5, 4, 6, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12093608931631872,[0, 2, 3, 1, 5, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (638,2959,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0638B013
