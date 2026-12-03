import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B056
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (366,9290,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9290,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR00LRR : native3View.lookup (366,9290,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9290,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 3, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,9290,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,2152720621883097)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-1359848396685640,0),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,9290,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,2152720621883097)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-1359848396685640,0),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 3, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,9290,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,9331,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR04LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR04LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR04LRR : native3View.lookup (366,9331,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9331,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR04RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR04RLR : native3View.lookup (366,9331,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9331,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR04RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR04RRR : native3View.lookup (366,9331,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9331,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,9331,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,9335,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR06LLR : native3View.lookup (366,9335,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9335,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR06LRR : native3View.lookup (366,9335,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9335,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06RLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR06RLR : native3View.lookup (366,9335,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9335,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR06RRR : native3View.lookup (366,9335,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9335,3,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,9335,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR07LLL : native3View.lookup (366,9336,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9336,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (366,9336,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9336,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (366,9336,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9336,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,9336,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR08RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR08RRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,9340,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR09LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 3, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR09LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR09LRL : native3View.lookup (366,9340,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9340,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR09RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 3, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR09RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR09RRL : native3View.lookup (366,9340,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9340,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,9340,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LLL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10LLR : native3View.lookup (366,9433,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LRL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10LRR : native3View.lookup (366,9433,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10RRL : native3View.lookup (366,9433,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10RRR : native3View.lookup (366,9433,3,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,3,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,9433,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11LL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11LLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11LLR : native3View.lookup (366,9433,4,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,4,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11LRL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11LRR : native3View.lookup (366,9433,5,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,5,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11RRR : native3View.lookup (366,9433,6,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,6,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,9433,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR12LL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR12LRL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12LRL : native3View.lookup (366,9433,7,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,7,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12RRL : native3View.lookup (366,9433,8,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,8,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 7, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,9433,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13LLL : native3View.lookup (366,9433,9,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,9,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LRL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (366,9433,10,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,10,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13RLL : native3View.lookup (366,9433,11,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,11,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 7]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13RRL : native3View.lookup (366,9433,12,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,12,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 7]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,9433,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR14LLR : native3View.lookup (366,9433,13,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9433,13,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done))

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,9433,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,9433,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B056
