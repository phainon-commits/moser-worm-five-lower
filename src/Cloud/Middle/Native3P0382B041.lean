import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(9149062643003162,9687242798473936),(10878787173485113,13598483966856391),(10763603109415485,11301783264886259),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645)]

def boxR00L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(9149062643003162,9687242798473936),(10878787173485113,12238635570170752),(10763603109415485,11301783264886259),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645)]

def boxR00LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(9149062643003162,9687242798473936),(10878787173485113,12238635570170752),(10763603109415485,11301783264886259),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨5292247640571392,[2, 10, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨42280993674365696,[12, 0, 8, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 7 true (.side 8 true) (.cut 3 6 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨23895697326220800,[4, 7, 12, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨588655396770048,[12, 0, 9, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,3) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(9149062643003162,9687242798473936),(10878787173485113,12238635570170752),(10763603109415485,11301783264886259),(4079545190056917,5439393586742556),(2152720621883097,3229080932824645)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(9149062643003162,9687242798473936),(12238635570170752,13598483966856391),(10763603109415485,11301783264886259),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645)]

def boxR00RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(9149062643003162,9687242798473936),(12238635570170752,13598483966856391),(10763603109415485,11301783264886259),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨5292247640571392,[2, 10, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨42280993674365696,[12, 0, 8, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 7 true (.side 8 true) (.cut 3 6 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨23895697326220800,[4, 7, 12, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨588655396770048,[12, 0, 9, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(9149062643003162,9687242798473936),(12238635570170752,13598483966856391),(10763603109415485,11301783264886259),(4079545190056917,5439393586742556),(2152720621883097,3229080932824645)]

def boxR00RRL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(9149062643003162,9687242798473936),(12238635570170752,13598483966856391),(10763603109415485,11301783264886259),(4079545190056917,5439393586742556),(2152720621883097,3229080932824645)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(9149062643003162,9687242798473936),(12238635570170752,13598483966856391),(10763603109415485,11301783264886259),(4079545190056917,5439393586742556),(2152720621883097,3229080932824645)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨5292247640571392,[2, 10, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨42280993674365696,[12, 0, 8, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 7 true (.side 8 true) (.cut 3 6 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨23895697326220800,[4, 7, 12, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨588655396770048,[12, 0, 9, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,4549,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(0,9432317002704587),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨24595216894263040,[8, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 4 6 true (.side 4 true) .terminal (.cut 3 7 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17865445116561152,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 3 true (.side 4 true) .terminal (.cut 0 4 true (.side 12 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal)))⟩,⟨⟨17034399482788352,[0, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12562532544315392,[7, 0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,4565,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR02L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR02LL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done .done) .done))

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def boxR02LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 9, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LRR : native3View.lookup (382,4585,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4585,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 0 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 9, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,4585,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨46013225606130176,[4, 7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6]⟩,(.cut 1 11 true (.side 12 true) (.cut 6 10 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal (.cut 3 5 true (.side 6 true) .terminal .terminal))) .terminal)⟩,⟨⟨14181109849121024,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5752202479007232,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2638492988836096,[6, 4, 7, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨1906679615474432,[6, 4, 7, 12, 0, 9, 2, 3, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1565883499358976,[7, 0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨46013225606130176,[4, 7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6]⟩,(.cut 1 11 true (.side 12 true) (.cut 6 10 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal (.cut 3 5 true (.side 6 true) .terminal .terminal))) .terminal)⟩,⟨⟨14181109849121024,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5752202479007232,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2638492988836096,[6, 4, 7, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨1906679615474432,[6, 4, 7, 12, 0, 9, 2, 3, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1565883499358976,[7, 0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (382,4635,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4635,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨46013225606130176,[4, 7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6]⟩,(.cut 1 11 true (.side 12 true) (.cut 6 10 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal (.cut 3 5 true (.side 6 true) .terminal .terminal))) .terminal)⟩,⟨⟨14181109849121024,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5752202479007232,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2638492988836096,[6, 4, 7, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨1906679615474432,[6, 4, 7, 12, 0, 9, 2, 3, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1565883499358976,[7, 0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,4635,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨46013225606130176,[4, 7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6]⟩,(.cut 1 11 true (.side 12 true) (.cut 6 10 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal (.cut 3 5 true (.side 6 true) .terminal .terminal))) .terminal)⟩,⟨⟨14181109849121024,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5752202479007232,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2638492988836096,[6, 4, 7, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨1906679615474432,[6, 4, 7, 12, 0, 9, 2, 3, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1565883499358976,[7, 0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (382,4635,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4635,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨46013225606130176,[4, 7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6]⟩,(.cut 1 11 true (.side 12 true) (.cut 6 10 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal (.cut 3 5 true (.side 6 true) .terminal .terminal))) .terminal)⟩,⟨⟨14181109849121024,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5752202479007232,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2638492988836096,[6, 4, 7, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨1906679615474432,[6, 4, 7, 12, 0, 9, 2, 3, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1565883499358976,[7, 0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨46013225606130176,[4, 7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6]⟩,(.cut 1 11 true (.side 12 true) (.cut 6 10 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal (.cut 3 5 true (.side 6 true) .terminal .terminal))) .terminal)⟩,⟨⟨14181109849121024,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5752202479007232,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2638492988836096,[6, 4, 7, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨1906679615474432,[6, 4, 7, 12, 0, 9, 2, 3, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1565883499358976,[7, 0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done (.branch (1,2) (.branch (2,2) (.branch (2,0) .done .done) .done) .done)) .done)) .done)

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (382,4635,2,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4635,2,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨46013225606130176,[4, 7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6]⟩,(.cut 1 11 true (.side 12 true) (.cut 6 10 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal (.cut 3 5 true (.side 6 true) .terminal .terminal))) .terminal)⟩,⟨⟨14181109849121024,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5752202479007232,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2638492988836096,[6, 4, 7, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨1906679615474432,[6, 4, 7, 12, 0, 9, 2, 3, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1565883499358976,[7, 0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,3) (.branch (2,0) .done .done) .done)) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,4635,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨35394183619783936,[7, 0, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18906079269803264,[1, 11, 6, 4, 7, 0, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨17757331148340736,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨35394183619783936,[7, 0, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18906079269803264,[1, 11, 6, 4, 7, 0, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨17757331148340736,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (382,4639,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4639,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨35394183619783936,[7, 0, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18906079269803264,[1, 11, 6, 4, 7, 0, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨17757331148340736,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,4639,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (382,4641,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4641,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,4641,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨24787300778076928,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨1715398892232192,[6, 4, 7, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1638818466120192,[6, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12916235338376448,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨894311132383744,[6, 4, 12, 0, 9, 2, 8, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3799536105238784,[4, 0, 9, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26305993325499648,[11, 6, 4, 7, 12, 0, 9, 2, 5, 3, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (382,4646,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4646,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨24787300778076928,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨1715398892232192,[6, 4, 7, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1638818466120192,[6, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12916235338376448,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨894311132383744,[6, 4, 12, 0, 9, 2, 8, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3799536105238784,[4, 0, 9, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26305993325499648,[11, 6, 4, 7, 12, 0, 9, 2, 5, 3, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩] (.branch (0,3) .done .done)

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨24787300778076928,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨1715398892232192,[6, 4, 7, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1638818466120192,[6, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12916235338376448,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨894311132383744,[6, 4, 12, 0, 9, 2, 8, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3799536105238784,[4, 0, 9, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26305993325499648,[11, 6, 4, 7, 12, 0, 9, 2, 5, 3, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,4646,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨24787300778076928,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨1715398892232192,[6, 4, 7, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1638818466120192,[6, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12916235338376448,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨894311132383744,[6, 4, 12, 0, 9, 2, 8, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3799536105238784,[4, 0, 9, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26305993325499648,[11, 6, 4, 7, 12, 0, 9, 2, 5, 3, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR08LRL : native3View.lookup (382,4646,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4646,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨24787300778076928,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨1715398892232192,[6, 4, 7, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1638818466120192,[6, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12916235338376448,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨894311132383744,[6, 4, 12, 0, 9, 2, 8, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3799536105238784,[4, 0, 9, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26305993325499648,[11, 6, 4, 7, 12, 0, 9, 2, 5, 3, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,3) (.branch (0,0) .done (.branch (1,0) (.branch (0,1) .done .done) .done)) .done)) .done)

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 7 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨24787300778076928,[11, 6, 4, 7, 12, 0, 9, 8, 5, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨1715398892232192,[6, 4, 7, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1638818466120192,[6, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12916235338376448,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨894311132383744,[6, 4, 12, 0, 9, 2, 8, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3799536105238784,[4, 0, 9, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26305993325499648,[11, 6, 4, 7, 12, 0, 9, 2, 5, 3, 1]⟩,(.cut 1 6 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,4646,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(8610882487532388,9687242798473936),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨7655559398530816,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨8371604216944128,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨22630324453108736,[6, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14359137472918784,[4, 0, 9, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3168808267429632,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15872160228995840,[4, 0, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done .done) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,11558711371827932),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨7655559398530816,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨8371604216944128,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨22630324453108736,[6, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14359137472918784,[4, 0, 9, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3168808267429632,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15872160228995840,[4, 0, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,11558711371827932),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (382,4650,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4650,0,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨7655559398530816,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨8371604216944128,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨22630324453108736,[6, 4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14359137472918784,[4, 0, 9, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3168808267429632,[6, 4, 12, 0, 9, 2, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15872160228995840,[4, 0, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,4650,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨45050197516310784,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨27007396521617152,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR10LLR : native3View.lookup (382,4653,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4653,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨45050197516310784,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨27007396521617152,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10LRR : native3View.lookup (382,4653,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4653,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 4 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,4653,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR11LLL : native3View.lookup (382,4660,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4660,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR11LLR : native3View.lookup (382,4660,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4660,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨19558298673935360,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨24313090846988544,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨4910828165196544,[4, 0, 5, 1, 11, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13643795770725376,[11, 6, 4, 7, 12, 0, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3595077903212032,[6, 4, 12, 0, 9, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6036502677870080,[6, 4, 7, 0, 9, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done (.branch (0,3) (.branch (1,0) (.branch (2,3) .done .done) .done) .done))) .done)

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(11839963420357033,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (382,4660,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4660,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨19558298673935360,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨24313090846988544,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨4910828165196544,[4, 0, 5, 1, 11, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13643795770725376,[11, 6, 4, 7, 12, 0, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3595077903212032,[6, 4, 12, 0, 9, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6036502677870080,[6, 4, 7, 0, 9, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,0) .done (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (382,4660,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4660,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(10878787173485113,11558711371827932),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨19558298673935360,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨24313090846988544,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨4910828165196544,[4, 0, 5, 1, 11, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13643795770725376,[11, 6, 4, 7, 12, 0, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3595077903212032,[6, 4, 12, 0, 9, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6036502677870080,[6, 4, 7, 0, 9, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,4660,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(11558711371827932,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(11558711371827932,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(11558711371827932,12238635570170752),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(11558711371827932,12238635570170752),(10763603109415485,11839963420357033),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨17440528754446848,[6, 4, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨3130997892953344,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨16898980531140608,[0, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨28929879133772032,[9, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5657207725615104,[1, 6, 4, 7, 12, 0]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(11558711371827932,12238635570170752),(11839963420357033,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR12LLR : native3View.lookup (382,4661,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4661,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(11558711371827932,12238635570170752),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨17440528754446848,[6, 4, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨3130997892953344,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨16898980531140608,[0, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨28929879133772032,[9, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5657207725615104,[1, 6, 4, 7, 12, 0]⟩,.terminal⟩] (.branch (0,0) .done (.branch (0,1) .done .done))

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,11301783264886259),(11558711371827932,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨17440528754446848,[6, 4, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨3130997892953344,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨16898980531140608,[0, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨28929879133772032,[9, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5657207725615104,[1, 6, 4, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,4661,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR13L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR13LL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR13LLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (382,4672,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13LLR : native3View.lookup (382,4672,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR13LRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (382,4672,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13LRR : native3View.lookup (382,4672,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,3,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,4672,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14LLL : native3View.lookup (382,4672,4,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,4,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14LLR : native3View.lookup (382,4672,5,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,5,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14LRL : native3View.lookup (382,4672,6,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,6,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14LRR : native3View.lookup (382,4672,7,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,7,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (382,4672,8,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,8,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (382,4672,9,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,9,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (382,4672,10,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,10,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (382,4672,11,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,11,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,4672,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR15L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR15LL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR15LLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (382,4672,12,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,12,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 6, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR15LRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (382,4672,13,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,13,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (382,4672,14,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4672,14,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,4672,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B041
