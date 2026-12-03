import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0302B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (302,282,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,282,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done .done)))

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (302,282,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,282,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (302,282,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (302,282,2,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,282,2,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (302,282,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,282,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (302,282,4,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,282,4,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (302,282,5,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,282,5,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (302,282,6,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,282,6,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLR : native3View.lookup (302,282,7,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,282,7,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (302,282,8,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,282,8,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (302,282,9,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,282,9,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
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

theorem source_R01 : hybridView.lookup (302,282,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (302,285,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,285,0,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (302,285,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (302,285,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,285,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (302,285,2,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,285,2,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (302,285,3,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,285,3,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (302,285,4,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,285,4,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (302,285,5,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,285,5,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.rotate 7 .terminal)⟩] (.branch (0,1) .done (.branch (2,0) (.branch (2,3) (.branch (1,1) .done .done) .done) .done))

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

theorem source_R03 : hybridView.lookup (302,285,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) .done (.branch (0,3) (.branch (2,1) .done (.branch (2,0) .done (.branch (1,1) (.branch (1,0) (.branch (0,1) .done .done) .done) .done))) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (0,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (302,298,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,298,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨29602599803070208,[6, 4, 0, 2, 3, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨42454994234857728,[6, 4, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 0 hit with left | right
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

theorem source_R04 : hybridView.lookup (302,298,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (302,298,1,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,298,1,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨29602599803070208,[6, 4, 0, 2, 3, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨42454994234857728,[6, 4, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨29602599803070208,[6, 4, 0, 2, 3, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨42454994234857728,[6, 4, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 0 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (302,298,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,298,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨29602599803070208,[6, 4, 0, 2, 3, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨42454994234857728,[6, 4, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (302,298,3,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,298,3,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨29602599803070208,[6, 4, 0, 2, 3, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨42454994234857728,[6, 4, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 0 hit with left | right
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

theorem source_R05 : hybridView.lookup (302,298,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (302,303,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LLL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (302,309,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,309,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 6, 4, 12, 9]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR07RLL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RLR : native3View.lookup (302,309,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,309,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) (.branch (0,1) .done (.branch (0,0) .done (.branch (2,0) .done .done))) .done) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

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

theorem source_R07 : hybridView.lookup (302,309,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩] .done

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

theorem source_R08 : hybridView.lookup (302,309,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (0,3) (.branch (2,0) .done (.branch (2,1) .done (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done))) .done))

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(0,3537118876014220),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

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

theorem source_R09 : hybridView.lookup (302,310,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (302,310,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,310,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR10LLR : native3View.lookup (302,310,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,310,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (302,310,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,310,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RLR : native3View.lookup (302,310,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,310,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (302,310,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,310,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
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

theorem source_R10 : hybridView.lookup (302,310,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LLL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 6, 4, 12, 9]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR11LRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (302,320,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,320,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (302,320,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR12LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR12LRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (302,323,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,323,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12LRR : native3View.lookup (302,323,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,323,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (302,323,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,323,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (302,323,3,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,323,3,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (302,323,4,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,323,4,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (302,323,5,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,323,5,0),boxR12RRR,exactR12RRR,hit⟩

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

theorem source_R12 : hybridView.lookup (302,323,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR13LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done)) .done)))

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done (.branch (1,1) .done .done)) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (302,323,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR14LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LLL : native3View.lookup (302,323,6,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,323,6,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (302,323,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (302,325,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,325,0,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR15RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (302,325,1,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,325,1,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (302,325,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,325,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (302,325,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,325,3,0),boxR15RRR,exactR15RRR,hit⟩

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

theorem source_R15 : hybridView.lookup (302,325,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0302B002
