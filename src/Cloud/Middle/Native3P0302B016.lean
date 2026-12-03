import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0302B016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,0),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR00LLL : native3View.lookup (302,706,4,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,706,4,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR00LLR : native3View.lookup (302,706,5,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,706,5,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (302,706,6,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,706,6,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR00LRR : native3View.lookup (302,706,7,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,706,7,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,0),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (302,706,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (302,718,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR02L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨2816347890283520,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨16231195484281344,[4, 0, 2, 3, 5, 1, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16559151908424448,[6, 4, 12, 0, 2, 3, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13303893182356992,[4, 0, 2, 8, 5, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨907300441544704,[5, 1, 11, 6, 4, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22239705131036928,[4, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,3) (.branch (0,0) .done (.branch (1,1) .done (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done)))) .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (302,718,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨2816347890283520,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨16231195484281344,[4, 0, 2, 3, 5, 1, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16559151908424448,[6, 4, 12, 0, 2, 3, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13303893182356992,[4, 0, 2, 8, 5, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨907300441544704,[5, 1, 11, 6, 4, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22239705131036928,[4, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR03RRR : native3View.lookup (302,718,0,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,718,0,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (302,718,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR04L : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨18951117172065536,[6, 4, 7, 0, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨24840582379057664,[4, 0, 9, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14288135289243392,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨13977759197561344,[2, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]

def boxR04RRL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,1076360310941548)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR04RRR : native3View.lookup (302,722,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,722,0,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (302,722,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨18951117172065536,[6, 4, 7, 0, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨24840582379057664,[4, 0, 9, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14288135289243392,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨13977759197561344,[2, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR05LRL : native3View.lookup (302,722,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,722,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

def boxR05R : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨18951117172065536,[6, 4, 7, 0, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨24840582379057664,[4, 0, 9, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14288135289243392,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨13977759197561344,[2, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR05RRR : native3View.lookup (302,722,4,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,722,4,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (302,722,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,7074237752028440),(-679924198342820,0),(8610882487532388,9149062643003162),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR06L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-679924198342820,0),(8610882487532388,9149062643003162),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9149062643003162),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨5797628527297536,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨15984881504847872,[6, 4, 7, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20204812332731136,[6, 4, 7, 0, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨19744448119537664,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10325823553513728,[6, 4, 12, 0, 9, 2, 8, 5, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (302,723,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,7074237752028440),(-679924198342820,0),(8610882487532388,9149062643003162),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-679924198342820,0),(8610882487532388,9149062643003162),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9149062643003162),(2719696793371278,3399620991714097),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨5797628527297536,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨15984881504847872,[6, 4, 7, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20204812332731136,[6, 4, 7, 0, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨19744448119537664,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10325823553513728,[6, 4, 12, 0, 9, 2, 8, 5, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (302,723,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,7074237752028440),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,2152720621883097)]

def boxR08L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10225422953944710),(-2719696793371279,0),(0,2152720621883097)]

def boxR08RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10225422953944710),(-1359848396685640,0),(0,2152720621883097)]

def boxR08RRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10225422953944710),(-1359848396685640,0),(0,1076360310941548)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(9687242798473936,10225422953944710),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (302,724,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR09LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR09RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR09RLL : native3View.lookup (302,726,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,726,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR09RLR : native3View.lookup (302,726,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,726,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9149062643003162,9687242798473936),(2719696793371278,3399620991714097),(10225422953944710,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (302,726,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR10L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨27910433118856960,[6, 4, 7, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨2845589063523584,[6, 4, 7, 12, 0, 2, 8, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10470265784320256,[4, 0, 9, 2, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20027451968535552,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5934914359594496,[6, 4, 12, 0, 2, 8, 3, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4868939743097088,[8, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,3) (.branch (0,0) .done (.branch (2,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)) .done) .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (302,731,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(0,3537118876014220),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨27910433118856960,[6, 4, 7, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨2845589063523584,[6, 4, 7, 12, 0, 2, 8, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10470265784320256,[4, 0, 9, 2, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20027451968535552,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5934914359594496,[6, 4, 12, 0, 2, 8, 3, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4868939743097088,[8, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (302,731,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨27910433118856960,[6, 4, 7, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨2845589063523584,[6, 4, 7, 12, 0, 2, 8, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10470265784320256,[4, 0, 9, 2, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20027451968535552,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5934914359594496,[6, 4, 12, 0, 2, 8, 3, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4868939743097088,[8, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR12RRL : native3View.lookup (302,731,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,731,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR12RRR : native3View.lookup (302,731,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,731,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (302,731,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(0,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(0,3537118876014220),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR13RRL : native3View.lookup (302,733,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,733,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (302,733,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR14L : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LL : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR14LLL : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR14LLR : native3View.lookup (302,733,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,733,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]

def boxR14LRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(0,1076360310941548)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR14LRR : native3View.lookup (302,733,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,733,2,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (302,733,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR15LRL : native3View.lookup (302,733,3,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,733,3,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (302,733,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0302B016
