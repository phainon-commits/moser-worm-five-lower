import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B130
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨13513632295297024,[7, 12, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 7 true (.side 12 true) (.cut 4 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩,⟨⟨30519578970288640,[7, 12, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨16599587646283776,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11424795126058496,[7, 12, 9, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,9242,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨13513632295297024,[7, 12, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 7 true (.side 12 true) (.cut 4 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩,⟨⟨30519578970288640,[7, 12, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨16599587646283776,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11424795126058496,[7, 12, 9, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,9242,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨30201433807724288,[7, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15737516803385856,[7, 0, 2, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7835933281345792,[7, 0, 9, 3, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18282710145472000,[4, 7, 12, 9, 2, 3, 1, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,9245,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨31964458949479168,[7, 12, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 4 8 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨9850324556338432,[7, 0, 9, 3, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14595263136404224,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15647547395706112,[6, 4, 7, 12, 0, 2, 1]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,9246,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨33643665222367232,[7, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩,⟨⟨228500827102976,[2, 1, 6, 4, 7, 12, 9, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38185427988457728,[7, 12, 0, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,9248,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR05LRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,8842797190035550),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR05LRL : native3View.lookup (270,9253,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9253,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(8842797190035550,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨8915124943715840,[7, 0, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨53020152373917696,[7, 0, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10122316720294400,[7, 0, 5, 1, 11, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,9253,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨13974206773110784,[4, 7, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 8 true (.side 12 true) (.cut 4 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal)) .terminal)⟩,⟨⟨11901697014793984,[7, 12, 9, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23730261765363968,[7, 12, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 7 true (.side 12 true) (.cut 4 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal)) .terminal)⟩,⟨⟨10359715777135104,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12091712707524096,[4, 7, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,9254,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨13974206773110784,[4, 7, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 8 true (.side 12 true) (.cut 4 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal)) .terminal)⟩,⟨⟨11901697014793984,[7, 12, 9, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23730261765363968,[7, 12, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 7 true (.side 12 true) (.cut 4 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal)) .terminal)⟩,⟨⟨10359715777135104,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12091712707524096,[4, 7, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,9254,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨53020152373917952,[7, 0, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9976804001325824,[7, 0, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9060637662684160,[7, 0, 3, 1, 11, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (0,3) .done .done) .done) .done)) .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR08LRL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,8842797190035550),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR08LRL : native3View.lookup (270,9258,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9258,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(8842797190035550,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨53020152373917952,[7, 0, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9976804001325824,[7, 0, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9060637662684160,[7, 0, 3, 1, 11, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-14278408165199213,-13598483966856393),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨53020152373917952,[7, 0, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9976804001325824,[7, 0, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9060637662684160,[7, 0, 3, 1, 11, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,9258,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨45881095334812160,[7, 12, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 7 true (.side 9 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16980409210285824,[7, 0, 2, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9196089492829952,[7, 12, 9, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,9259,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨45881095334812160,[7, 12, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 7 true (.side 9 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16980409210285824,[7, 0, 2, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9196089492829952,[7, 12, 9, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,9259,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨33524133455507712,[7, 12, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 7 true (.side 12 true) (.cut 4 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩,⟨⟨24582372945910016,[7, 0, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5253590878231040,[1, 6, 4, 7, 12, 9]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8697496758279168,[1, 6, 4, 7, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,9263,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨994500064184320,[7, 0, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨848986072968704,[1, 6, 4, 7, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29173016892315392,[7, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩,⟨⟨41041091008459520,[1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨994500064184320,[7, 0, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨848986072968704,[1, 6, 4, 7, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29173016892315392,[7, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩,⟨⟨41041091008459520,[1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,9265,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨14560379731528192,[7, 12, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 7 true (.side 12 true) (.cut 4 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩,⟨⟨30519578970288640,[7, 12, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨16599587646283776,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10378047689827328,[7, 12, 9, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,9273,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨30475637724706304,[7, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13832931727340544,[7, 0, 2, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9397277784903680,[7, 0, 9, 3, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18351746800977408,[6, 4, 7, 12, 9, 0, 2, 3, 1]⟩,(.cut 2 7 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,9275,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨32469975614179840,[7, 12, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 4 8 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨9182330541977600,[7, 0, 9, 3, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15327388195138560,[4, 7, 12, 0, 2, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨15077899686631936,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,9276,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B130
