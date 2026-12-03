import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,4835,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR01LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR01LLL : native3View.lookup (382,4835,2,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4835,2,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR01LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

theorem exactR01LRL : native3View.lookup (382,4835,3,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4835,3,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,3229080932824645)]

def boxR01RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,3229080932824645)]

theorem exactR01RLL : native3View.lookup (382,4835,4,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4835,4,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(2152720621883097,3229080932824645)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194)]

def boxR01RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194)]

theorem exactR01RRL : native3View.lookup (382,4835,5,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4835,5,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(16318180760227669,17678029156913308),(10763603109415485,11839963420357033),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,4835,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨20416082784674560,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18128918112986624,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3647464888003072,[11, 6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨983204105274112,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24379002374187008,[9, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1067200842621440,[2, 1, 3, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3435720930181120,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨20416082784674560,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18128918112986624,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3647464888003072,[11, 6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨983204105274112,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24379002374187008,[9, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1067200842621440,[2, 1, 3, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3435720930181120,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR02RRL : native3View.lookup (382,4837,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4837,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨20416082784674560,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18128918112986624,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3647464888003072,[11, 6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨983204105274112,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24379002374187008,[9, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1067200842621440,[2, 1, 3, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3435720930181120,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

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

theorem source_R02 : hybridView.lookup (382,4837,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨20416082784674560,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18128918112986624,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3647464888003072,[11, 6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨983204105274112,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24379002374187008,[9, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1067200842621440,[2, 1, 3, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3435720930181120,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR03RLL : native3View.lookup (382,4837,1,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4837,1,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (382,4837,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4837,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(12238635570170752,13598483966856391),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (382,4837,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4837,3,0),boxR03RRR,exactR03RRR,hit⟩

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

theorem source_R03 : hybridView.lookup (382,4837,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨20416082784674560,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18128918112986624,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3647464888003072,[11, 6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨983204105274112,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24379002374187008,[9, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1067200842621440,[2, 1, 3, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3435720930181120,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨20416082784674560,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18128918112986624,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3647464888003072,[11, 6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨983204105274112,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24379002374187008,[9, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1067200842621440,[2, 1, 3, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3435720930181120,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(13598483966856391,16318180760227669),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(13598483966856391,14958332363542030),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (382,4837,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4837,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(11839963420357033,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (382,4837,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4837,5,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,4837,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨21334909297928704,[2, 1, 3, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4271733382820864,[0, 2, 1, 3, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4444067347457792,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨5842965007683584,[8, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34818652036017152,[6, 4, 7, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1345266966019840,[6, 4, 12, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨21334909297928704,[2, 1, 3, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4271733382820864,[0, 2, 1, 3, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4444067347457792,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨5842965007683584,[8, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34818652036017152,[6, 4, 7, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1345266966019840,[6, 4, 12, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,4838,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨21990487828036096,[6, 4, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨25134713270463488,[8, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨15518030463713024,[6, 4, 7, 0, 9, 8, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨9414362475715328,[6, 4, 7, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) (.branch (2,1) .done (.branch (2,0) .done .done)) .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,4938,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨11457981420818176,[7, 0, 8, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3132951437585152,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9876257850506240,[7, 0, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10965367412686336,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24228827087477760,[6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1324262125244160,[4, 7, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11071946703610112,[7, 0, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨11457981420818176,[7, 0, 8, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3132951437585152,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9876257850506240,[7, 0, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10965367412686336,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24228827087477760,[6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1324262125244160,[4, 7, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11071946703610112,[7, 0, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨11457981420818176,[7, 0, 8, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3132951437585152,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9876257850506240,[7, 0, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10965367412686336,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24228827087477760,[6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1324262125244160,[4, 7, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11071946703610112,[7, 0, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (382,4948,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4948,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : hybridView.lookup (382,4948,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨11457981420818176,[7, 0, 8, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3132951437585152,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9876257850506240,[7, 0, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10965367412686336,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24228827087477760,[6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1324262125244160,[4, 7, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11071946703610112,[7, 0, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨11457981420818176,[7, 0, 8, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3132951437585152,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9876257850506240,[7, 0, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10965367412686336,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24228827087477760,[6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1324262125244160,[4, 7, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11071946703610112,[7, 0, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,4948,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (382,4957,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4957,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (382,4957,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4957,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) (.branch (2,0) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done))

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,4957,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,4957,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,9518938776799473),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (382,4957,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4957,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (382,4957,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4957,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,4957,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(129989118693522589,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9149062643003162),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,4957,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(10763603109415485,11839963420357033),(0,2719696793371278),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,4969,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(10763603109415485,11839963420357033),(0,2719696793371278),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,3537118876014220),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,4969,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,4969,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B044
