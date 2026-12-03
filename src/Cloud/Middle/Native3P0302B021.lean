import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0302B021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR00L : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(10763603109415485,11839963420357033),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR00LL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR00LLL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-679924198342820,0),(2152720621883097,2690900777353871)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-679924198342820,0),(2690900777353871,3229080932824645)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨49928118942792960,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22129475095134976,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(11301783264886259,11839963420357033),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR00LRL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(11301783264886259,11839963420357033),(-679924198342820,0),(2152720621883097,2690900777353871)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(11301783264886259,11839963420357033),(-679924198342820,0),(2690900777353871,3229080932824645)]

theorem exactR00LRR : native3View.lookup (302,856,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,856,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR00RL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(3399620991714097,4079545190056917),(10763603109415485,11301783264886259),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨49928118942792960,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22129475095134976,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR00RRL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-679924198342820,0),(2152720621883097,2690900777353871)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-679924198342820,0),(9687242798473936,10225422953944710),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-679924198342820,0),(2690900777353871,3229080932824645)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨49928118942792960,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22129475095134976,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (302,856,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(8842797190035550,10611356628042660),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR01L : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(8842797190035550,10611356628042660),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(10763603109415485,11839963420357033),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR01LL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(8842797190035550,10611356628042660),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨49928118942792960,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22129475095134976,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(8842797190035550,10611356628042660),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(11301783264886259,11839963420357033),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR01LRL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(8842797190035550,10611356628042660),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(11301783264886259,11839963420357033),(-679924198342820,0),(2152720621883097,2690900777353871)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(8842797190035550,10611356628042660),(-679924198342820,0),(9687242798473936,10225422953944710),(2719696793371278,3399620991714097),(11301783264886259,11839963420357033),(-679924198342820,0),(2690900777353871,3229080932824645)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨49928118942792960,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22129475095134976,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(8842797190035550,10611356628042660),(-679924198342820,0),(9687242798473936,10225422953944710),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨49928118942792960,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22129475095134976,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (302,856,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨14797928857581568,[6, 4, 12, 0, 8, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22908182044057600,[0, 8, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27832012525651712,[4, 0, 9, 8, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6519470610637056,[8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (302,858,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨19574625797504256,[6, 4, 12, 0, 8, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13255008341045248,[0, 9, 1, 6, 4]⟩,.terminal⟩,⟨⟨28617169635021056,[0, 8, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10610790264357376,[8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,1179039625338073),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (302,880,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(2719696793371278,3399620991714097),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (302,881,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-679924198342820,0),(10225422953944710,10763603109415485),(3399620991714097,4079545190056917),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (302,886,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (302,892,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,892,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (302,892,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (302,892,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,892,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (302,892,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,892,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (302,892,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (302,893,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (302,893,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,893,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (302,893,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,893,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (302,893,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (302,894,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,894,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRR : native3View.lookup (302,894,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,894,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (302,894,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11LRL : native3View.lookup (302,894,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,894,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (302,894,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,894,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (302,894,4,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,894,4,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (302,894,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨28799573490848768,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19107570263011072,[0, 2, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5527509801699072,[0, 9, 1, 6, 4]⟩,.terminal⟩,⟨⟨6485239792571136,[4, 0, 5, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12137700689797888,[4, 0, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (302,898,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (302,902,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,902,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (302,902,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14LRL : native3View.lookup (302,902,1,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,902,1,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (302,902,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,902,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (302,902,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,902,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (302,902,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-1359848396685640,-679924198342820),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-1359848396685640,-679924198342820),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-1359848396685640,-679924198342820),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨26401280036309760,[11, 6, 4, 7, 12, 0, 2, 5, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨577215936372480,[6, 4, 7, 0, 9, 10, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10299902819713536,[6, 4, 7, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨23393204530381568,[6, 4, 7, 12, 0, 9, 5, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨11385990715150592,[4, 0, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done (.branch (1,1) (.branch (1,0) (.branch (2,3) .done .done) .done) .done)) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (302,904,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0302B021
