import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR00LRL : native3View.lookup (334,900,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,900,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-679924198342820,0),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,900,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-339962099171410,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-339962099171410,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR01LL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-339962099171410,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨8584013007073024,[4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11895462678629632,[2, 3, 1, 11, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨51578118352225280,[4, 7, 0, 2, 5, 3, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-339962099171410,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR01LRL : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-339962099171410,0),(9687242798473936,10225422953944710),(-1359848396685640,-679924198342820),(2152720621883097,3229080932824645)]

theorem exactR01LRL : native3View.lookup (334,904,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,904,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-339962099171410,0),(9687242798473936,10225422953944710),(-679924198342820,0),(2152720621883097,3229080932824645)]

theorem exactR01LRR : native3View.lookup (334,904,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,904,2,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(8072702332061613,8610882487532388),(-339962099171410,0),(9687242798473936,10225422953944710),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,904,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RLL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (334,909,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,909,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRL : native3View.lookup (334,909,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,909,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (334,909,2,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,909,2,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,909,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (334,909,3,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,909,3,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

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

theorem source_R03 : hybridView.lookup (334,909,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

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

theorem source_R04 : hybridView.lookup (334,910,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR05RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (334,910,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,910,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (334,910,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR06RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (334,910,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,910,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (334,910,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,910,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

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

theorem source_R06 : hybridView.lookup (334,910,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (334,910,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,910,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LRR : native3View.lookup (334,910,4,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,910,4,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR07RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RLR : native3View.lookup (334,910,5,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,910,5,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (334,910,6,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,910,6,0),boxR07RRR,exactR07RRR,hit⟩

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

theorem source_R07 : hybridView.lookup (334,910,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR08LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR08LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR08RLL : native3View.lookup (334,910,7,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,910,7,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨26291804900005376,[7, 0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18935173363639040,[7, 12, 0, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14188401510128896,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6948505635091712,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3094239288715520,[3, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1683588629332736,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨915880711014656,[7, 0, 8, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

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

theorem source_R08 : hybridView.lookup (334,910,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (334,912,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,912,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LLR : native3View.lookup (334,912,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,912,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR09LRL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (334,912,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,912,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (334,912,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,912,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09RLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (334,912,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,912,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (1,3) .done .done)) .done))

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (334,912,5,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,912,5,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (334,912,6,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,912,6,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,912,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (334,912,7,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,912,7,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LRL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,912,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,3537118876014220),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨23878369398601216,[7, 0, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨12966045960466432,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1504429486889472,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨19227839089391616,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13161897572924672,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1319012529654528,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,3537118876014220),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨23878369398601216,[7, 0, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨12966045960466432,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1504429486889472,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨19227839089391616,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13161897572924672,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1319012529654528,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,3537118876014220),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨23878369398601216,[7, 0, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨12966045960466432,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1504429486889472,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨19227839089391616,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13161897572924672,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1319012529654528,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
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

theorem source_R11 : hybridView.lookup (334,918,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR12RLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨23878369398601216,[7, 0, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨12966045960466432,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1504429486889472,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨19227839089391616,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13161897572924672,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1319012529654528,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨23878369398601216,[7, 0, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨12966045960466432,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1504429486889472,[7, 0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨19227839089391616,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13161897572924672,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1319012529654528,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,918,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,3537118876014220),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7, 12]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,3537118876014220),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(0,3537118876014220),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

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

theorem source_R13 : hybridView.lookup (334,920,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RLL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (334,920,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,920,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (334,920,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,920,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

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

theorem source_R14 : hybridView.lookup (334,920,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,3537118876014220),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨13360630034121216,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3281234771529472,[6, 4, 7, 12, 0, 8, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14146991117763328,[4, 7, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16491598854723584,[7, 0, 8, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨24777139259790336,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RLL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,3537118876014220),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨13360630034121216,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3281234771529472,[6, 4, 7, 12, 0, 8, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14146991117763328,[4, 7, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16491598854723584,[7, 0, 8, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨24777139259790336,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,3537118876014220),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done .done) .done))

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨13360630034121216,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨3281234771529472,[6, 4, 7, 12, 0, 8, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14146991117763328,[4, 7, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16491598854723584,[7, 0, 8, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨24777139259790336,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,921,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B025
