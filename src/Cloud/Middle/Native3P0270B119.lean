import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B119
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR00LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 0 2 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,8913,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR01LL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨3124693291252480,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨54359670522706944,[7, 9, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨14573230223968512,[7, 9, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR01LRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR01LRL : native3View.lookup (270,8917,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8917,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(8842797190035550,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨3124693291252480,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨54359670522706944,[7, 9, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨14573230223968512,[7, 9, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨3124693291252480,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨54359670522706944,[7, 9, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨14573230223968512,[7, 9, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR01RRL : native3View.lookup (270,8917,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8917,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(8842797190035550,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨3124693291252480,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨54359670522706944,[7, 9, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨14573230223968512,[7, 9, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,8917,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR02LL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨3124693291252480,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨54359670522706944,[7, 9, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨14573230223968512,[7, 9, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR02LRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR02LRL : native3View.lookup (270,8917,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8917,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(8842797190035550,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨3124693291252480,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨54359670522706944,[7, 9, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨14573230223968512,[7, 9, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR02RL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨3124693291252480,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨54359670522706944,[7, 9, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨14573230223968512,[7, 9, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR02RRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR02RRL : native3View.lookup (270,8917,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8917,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(8842797190035550,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨3124693291252480,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨54359670522706944,[7, 9, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨14573230223968512,[7, 9, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,8917,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR03RLL : native3View.lookup (270,8942,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8942,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (270,8942,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8942,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (270,8942,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8942,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (270,8942,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8942,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,8942,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,8942,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (270,8942,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8942,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,8942,5,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8942,5,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,8942,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR06LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR06LLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR06LLL : native3View.lookup (270,8942,7,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8942,7,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7, 9]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR06LRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR06LRL : native3View.lookup (270,8942,8,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8942,8,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR06LRR : native3View.lookup (270,8942,9,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8942,9,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,8942,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR07LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,8942,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨17619772315612416,[12, 9, 0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨13519540434973440,[7, 12, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨20767297208692992,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10990909544342272,[7, 12, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨9160074534306816,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,8944,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (1,1) (.branch (2,3) .done .done) .done) .done) .done)))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨10408873732387840,[7, 12, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6766027225841920,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22498476408261632,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16902818189437184,[12, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨131065204878336,[7, 0, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15350333277121024,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,8945,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨10408873732387840,[7, 12, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6766027225841920,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22498476408261632,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16902818189437184,[12, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨131065204878336,[7, 0, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15350333277121024,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,8945,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-13598483966856393,-12918559768513574),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(3229080932824645,3767261088295419)]

def boxR11L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,7958517471031995),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-13598483966856393,-12918559768513574),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(3229080932824645,3767261088295419)]

def boxR11LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,7958517471031995),(-15638256561884852,-15298294462713442),(10225422953944710,10763603109415485),(-13598483966856393,-12918559768513574),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(3229080932824645,3767261088295419)]

def boxR11LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,7958517471031995),(-15638256561884852,-15298294462713442),(10225422953944710,10763603109415485),(-13598483966856393,-13258521867684984),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(3229080932824645,3767261088295419)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨22543785232593920,[7, 9, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨16885245837998592,[7, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨32628562967335424,[7, 12, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,7958517471031995),(-15638256561884852,-15298294462713442),(10225422953944710,10763603109415485),(-13258521867684984,-12918559768513574),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(3229080932824645,3767261088295419)]

theorem exactR11LLR : native3View.lookup (270,8950,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8950,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,7958517471031995),(-15298294462713442,-14958332363542032),(10225422953944710,10763603109415485),(-13598483966856393,-12918559768513574),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(3229080932824645,3767261088295419)]

def boxR11LRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,7958517471031995),(-15298294462713442,-14958332363542032),(10225422953944710,10763603109415485),(-13598483966856393,-13258521867684984),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(3229080932824645,3767261088295419)]

theorem exactR11LRL : native3View.lookup (270,8950,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8950,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,7958517471031995),(-15298294462713442,-14958332363542032),(10225422953944710,10763603109415485),(-13258521867684984,-12918559768513574),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(3229080932824645,3767261088295419)]

theorem exactR11LRR : native3View.lookup (270,8950,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8950,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7958517471031995,8842797190035550),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-13598483966856393,-12918559768513574),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(3229080932824645,3767261088295419)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨22543785232593920,[7, 9, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨16885245837998592,[7, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨32628562967335424,[7, 12, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,8950,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RLL : native3View.lookup (270,8963,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8963,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (270,8963,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8963,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨32968561812410368,[7, 12, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20919810130635520,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨8855933257961216,[7, 12, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9313288836920832,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,8963,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR13RLL : native3View.lookup (270,8963,2,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8963,2,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨32968561812410368,[7, 12, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20919810130635520,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨8855933257961216,[7, 12, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9313288836920832,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,8963,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10494513031680097),(-12578597669342164,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14L : Box := [(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-12238635570170754,-11898673470999344),(10225422953944710,10494513031680097),(-12578597669342164,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-12238635570170754,-11898673470999344),(10225422953944710,10494513031680097),(-12578597669342164,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨40699734876862208,[7, 9, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨31357859161065728,[7, 0, 2, 5, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,8985,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10494513031680097,10763603109415485),(-12578597669342164,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10494513031680097,10763603109415485),(-12578597669342164,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10494513031680097,10763603109415485),(-12578597669342164,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,8987,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B119
