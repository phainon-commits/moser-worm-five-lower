import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0302B031
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2719696793371278,3059658892542687),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2719696793371278,3059658892542687),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR00LL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(2719696793371278,3059658892542687),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR00LLL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(2719696793371278,3059658892542687),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2152720621883097,3229080932824645)]

theorem exactR00LLL : native3View.lookup (302,1429,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1429,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(2719696793371278,3059658892542687),(11301783264886259,11839963420357033),(-679924198342820,0),(2152720621883097,3229080932824645)]

theorem exactR00LLR : native3View.lookup (302,1429,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1429,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(8842797190035550,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2719696793371278,3059658892542687),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-339962099171410,0),(10763603109415485,11301783264886259),(2719696793371278,3059658892542687),(11301783264886259,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (302,1429,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,14148475504056880),(-679924198342820,0),(10763603109415485,11301783264886259),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,2358079250676146),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-679924198342820,0),(10763603109415485,11301783264886259),(3399620991714097,4079545190056917),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (302,1433,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,-679924198342820),(10763603109415485,11301783264886259),(2719696793371278,3399620991714097),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(10763603109415485,11301783264886259),(2719696793371278,3399620991714097),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(10763603109415485,11301783264886259),(2719696793371278,3399620991714097),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(10763603109415485,11301783264886259),(2719696793371278,3399620991714097),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(10763603109415485,11301783264886259),(2719696793371278,3399620991714097),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR02LLR : native3View.lookup (302,1449,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1449,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(10763603109415485,11301783264886259),(2719696793371278,3399620991714097),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(10763603109415485,11301783264886259),(2719696793371278,3399620991714097),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(10763603109415485,11301783264886259),(2719696793371278,3399620991714097),(11839963420357033,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) (.branch (0,1) (.branch (1,0) .done .done) .done) .done) .done)

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(10763603109415485,11301783264886259),(2719696793371278,3399620991714097),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (302,1449,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (302,1453,0,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1453,0,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (302,1453,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (302,1453,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1453,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (302,1453,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨11907712829363968,[6, 4, 7, 0, 9, 10, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3036206129827328,[6, 4, 12, 0, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨28879120276254720,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨24563075896838912,[5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3671478905643008,[4, 0, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-679924198342820,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨11907712829363968,[6, 4, 7, 0, 9, 10, 1]⟩,(.cut 0 2 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3036206129827328,[6, 4, 12, 0, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨28879120276254720,[6, 4, 7, 12, 0, 9, 8, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨24563075896838912,[5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3671478905643008,[4, 0, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (302,1454,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR06LRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (302,1456,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1456,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RLR : native3View.lookup (302,1456,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1456,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (302,1456,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1456,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (302,1456,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4, 12, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR07RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR07RRL : native3View.lookup (302,1456,3,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,1456,3,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (302,1456,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(141484755040568805,155633230544625685),(0,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(0,1359848396685639),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(0,2358079250676146),(141484755040568805,155633230544625685),(0,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(0,1359848396685639),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨37389136369406208,[8, 1, 6, 4, 0]⟩,.terminal⟩,⟨⟨34668457668521728,[1, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(141484755040568805,155633230544625685),(0,14148475504056880),(-1359848396685640,0),(10763603109415485,11839963420357033),(0,1359848396685639),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (302,1489,0,0) = some boxR08 := by native_decide
end FifthStrict.CloudMiddle.Native3P0302B031
