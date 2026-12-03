import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B043
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(13598483966856391,16318180760227669),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(1614540466412322,2152720621883097)]

def boxR00L : Box := [(0,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(8610882487532388,9149062643003162),(13598483966856391,16318180760227669),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(1614540466412322,2152720621883097)]

def boxR00LL : Box := [(0,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(8610882487532388,9149062643003162),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(1614540466412322,2152720621883097)]

def boxR00LLL : Box := [(0,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(8610882487532388,9149062643003162),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(1614540466412322,2152720621883097)]

theorem exactR00LLL : native3View.lookup (382,4707,17,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4707,17,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(8610882487532388,9149062643003162),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(1614540466412322,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(8610882487532388,9149062643003162),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(1614540466412322,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(8610882487532388,9149062643003162),(13598483966856391,16318180760227669),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(1614540466412322,2152720621883097)]

def boxR00RL : Box := [(0,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(8610882487532388,9149062643003162),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(1614540466412322,2152720621883097)]

def boxR00RLL : Box := [(0,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(8610882487532388,9149062643003162),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(1614540466412322,2152720621883097)]

theorem exactR00RLL : native3View.lookup (382,4707,18,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4707,18,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(8610882487532388,9149062643003162),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(1614540466412322,2152720621883097)]

theorem exactR00RLR : native3View.lookup (382,4707,19,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4707,19,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(8610882487532388,9149062643003162),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(1614540466412322,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,4707,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR01LLL : native3View.lookup (382,4755,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4755,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR01LLR : native3View.lookup (382,4755,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4755,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (382,4755,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4755,2,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨40830927995888640,[7, 0, 8, 2, 5, 3, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6531327613001984,[7, 0, 8, 5, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24695338429037312,[8, 3, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,4755,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR02LLL : native3View.lookup (382,4755,3,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4755,3,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR02LLR : native3View.lookup (382,4755,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4755,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR02LRL : native3View.lookup (382,4755,5,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4755,5,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (382,4755,6,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4755,6,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨40830927995888640,[7, 0, 8, 2, 5, 3, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6531327613001984,[7, 0, 8, 5, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24695338429037312,[8, 3, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,4755,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨42524310030139136,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨2200357392033536,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨415340010635264,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10288657143724800,[3, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨10941681527590912,[1, 11, 6, 4, 7, 12, 0, 9, 2, 10]⟩,(.cut 2 7 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5687247933804288,[11, 6, 4, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03RLL : native3View.lookup (382,4760,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4760,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨42524310030139136,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨2200357392033536,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨415340010635264,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10288657143724800,[3, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨10941681527590912,[1, 11, 6, 4, 7, 12, 0, 9, 2, 10]⟩,(.cut 2 7 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5687247933804288,[11, 6, 4, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (382,4760,1,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4760,1,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (382,4760,2,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4760,2,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,4760,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨10765487024921600,[6, 4, 7, 12, 0, 9, 2, 5, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15730973054649600,[12, 0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1239416749696512,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨628748200619008,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨32832868363202560,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨1273736774866176,[6, 4, 7, 0, 9, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨9586363869972480,[11, 6, 4, 7, 12, 0, 9, 2, 3, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done) .done)) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR04RLL : native3View.lookup (382,4763,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4763,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (382,4763,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4763,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨10765487024921600,[6, 4, 7, 12, 0, 9, 2, 5, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15730973054649600,[12, 0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1239416749696512,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨628748200619008,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨32832868363202560,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨1273736774866176,[6, 4, 7, 0, 9, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨9586363869972480,[11, 6, 4, 7, 12, 0, 9, 2, 3, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,3) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)) .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,4763,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR05LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR05LLL : native3View.lookup (382,4765,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR05LRL : native3View.lookup (382,4765,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR05LRR : native3View.lookup (382,4765,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (382,4765,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (382,4765,4,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,4,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (382,4765,5,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,5,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (382,4765,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR06LLL : native3View.lookup (382,4765,6,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,6,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (382,4765,7,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,7,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06RLL : native3View.lookup (382,4765,8,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,8,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(12238635570170752,13598483966856391),(11839963420357033,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (382,4765,9,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,9,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(11839963420357033,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (382,4765,10,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,10,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,4765,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(13598483966856391,14958332363542030),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR07LLL : native3View.lookup (382,4765,11,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,11,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(13598483966856391,14958332363542030),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(13598483966856391,14958332363542030),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR07LRR : native3View.lookup (382,4765,12,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,12,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(13598483966856391,14958332363542030),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (382,4765,13,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,13,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(13598483966856391,14958332363542030),(11839963420357033,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (382,4765,14,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,14,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(13598483966856391,14958332363542030),(11839963420357033,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (382,4765,15,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,15,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,4765,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR08LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR08LLL : native3View.lookup (382,4765,16,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,16,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(14958332363542030,16318180760227669),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (0,3) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RLL : native3View.lookup (382,4765,17,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,17,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,9687242798473936),(14958332363542030,16318180760227669),(11839963420357033,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(11839963420357033,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (382,4765,18,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4765,18,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (382,4765,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨22135457503692032,[4, 0, 2, 3, 1, 11, 6]⟩,.terminal⟩,⟨⟨9494092083211520,[4, 0, 2, 5, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨5510032450069248,[0, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨6207663313517824,[6, 4, 12, 0, 9, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5190225809467392,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7809432301417472,[4, 0, 9, 2, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨15710690576552448,[6, 4, 12, 0, 9, 8, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)) .done)) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨22135457503692032,[4, 0, 2, 3, 1, 11, 6]⟩,.terminal⟩,⟨⟨9494092083211520,[4, 0, 2, 5, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨5510032450069248,[0, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨6207663313517824,[6, 4, 12, 0, 9, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5190225809467392,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7809432301417472,[4, 0, 9, 2, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨15710690576552448,[6, 4, 12, 0, 9, 8, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(11839963420357033,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (382,4820,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4820,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨22135457503692032,[4, 0, 2, 3, 1, 11, 6]⟩,.terminal⟩,⟨⟨9494092083211520,[4, 0, 2, 5, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨5510032450069248,[0, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨6207663313517824,[6, 4, 12, 0, 9, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5190225809467392,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7809432301417472,[4, 0, 9, 2, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨15710690576552448,[6, 4, 12, 0, 9, 8, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,12916323731298582),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨22135457503692032,[4, 0, 2, 3, 1, 11, 6]⟩,.terminal⟩,⟨⟨9494092083211520,[4, 0, 2, 5, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨5510032450069248,[0, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨6207663313517824,[6, 4, 12, 0, 9, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5190225809467392,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7809432301417472,[4, 0, 9, 2, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨15710690576552448,[6, 4, 12, 0, 9, 8, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(11839963420357033,12916323731298582),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,4820,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,0) (.branch (0,1) (.branch (1,3) .done .done) .done) .done))

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7]⟩,.terminal⟩] (.branch (1,3) (.branch (2,0) (.branch (0,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done) .done) .done)

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨43864154577203712,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4633792222806784,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11947208735291392,[11, 6, 4, 7, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2891962023203840,[9, 10, 3, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2032741529825792,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨6687734949596416,[6, 4, 7, 12, 0, 2, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨43864154577203712,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4633792222806784,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11947208735291392,[11, 6, 4, 7, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2891962023203840,[9, 10, 3, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2032741529825792,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨6687734949596416,[6, 4, 7, 12, 0, 2, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,4829,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(9687242798473936,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨43864154577203712,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4633792222806784,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11947208735291392,[11, 6, 4, 7, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2891962023203840,[9, 10, 3, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2032741529825792,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨6687734949596416,[6, 4, 7, 12, 0, 2, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR11RLL : native3View.lookup (382,4829,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4829,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

theorem exactR11RLR : native3View.lookup (382,4829,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4829,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨43864154577203712,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4633792222806784,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11947208735291392,[11, 6, 4, 7, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2891962023203840,[9, 10, 3, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2032741529825792,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨6687734949596416,[6, 4, 7, 12, 0, 2, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,4829,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR12LLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR12LLL : native3View.lookup (382,4830,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4830,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨46070185604602880,[11, 6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8785556813443072,[6, 4, 7, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8053323553457920,[11, 6, 4, 7, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6105320129264896,[6, 4, 7, 12, 0, 2, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3043207937159168,[8, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 0 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨46070185604602880,[11, 6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8785556813443072,[6, 4, 7, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8053323553457920,[11, 6, 4, 7, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6105320129264896,[6, 4, 7, 12, 0, 2, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3043207937159168,[8, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨46070185604602880,[11, 6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8785556813443072,[6, 4, 7, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8053323553457920,[11, 6, 4, 7, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6105320129264896,[6, 4, 7, 12, 0, 2, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3043207937159168,[8, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,4830,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR13LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR13LLL : native3View.lookup (382,4835,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4835,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR13LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

theorem exactR13LRL : native3View.lookup (382,4835,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4835,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,3229080932824645)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (382,4835,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (0,0) (.branch (1,3) .done .done) .done) .done))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] (.branch (2,0) (.branch (1,3) (.branch (0,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done) .done) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,4835,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,4835,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B043
