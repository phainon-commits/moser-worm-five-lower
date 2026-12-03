import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨34181577835835904,[12, 0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19450049908557312,[12, 0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18425966293534720,[7, 12, 0, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 3 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,1209,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨22341936070575360,[7, 12, 0, 8, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19468852680342272,[7, 12, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16385487551524864,[7, 0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨8715261258380800,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3523583494939904,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1622472982164736,[0, 9, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨22341936070575360,[7, 12, 0, 8, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19468852680342272,[7, 12, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16385487551524864,[7, 0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨8715261258380800,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3523583494939904,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1622472982164736,[0, 9, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,1212,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (334,1217,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1217,0,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (334,1217,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (334,1217,1,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1217,1,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R03 : hybridView.lookup (334,1217,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (334,1218,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1218,0,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (334,1218,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (334,1218,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1218,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R05 : hybridView.lookup (334,1218,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨9578548583461376,[0, 9, 1, 4, 7]⟩,.terminal⟩,⟨⟨10538523425108224,[7, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29254686262065152,[7, 12, 0, 8, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19751555055997184,[2, 1, 4, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2934280711296000,[4, 7, 12, 0, 8, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (0,3) .done .done) .done) .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,1232,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] (.branch (2,0) .done .done)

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

theorem source_R07 : hybridView.lookup (334,1238,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (334,1238,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1238,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (334,1238,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (334,1239,0,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1239,0,0),boxR09RRR,exactR09RRR,hit⟩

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

theorem source_R09 : hybridView.lookup (334,1239,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done .done) .done)

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (334,1239,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1239,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R10 : hybridView.lookup (334,1239,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (334,1241,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1241,0,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (334,1241,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1241,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (334,1241,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1241,2,0),boxR11RRR,exactR11RRR,hit⟩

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

theorem source_R11 : hybridView.lookup (334,1241,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12LRL : native3View.lookup (334,1241,3,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1241,3,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (334,1241,4,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1241,4,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (334,1241,5,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1241,5,0),boxR12RRR,exactR12RRR,hit⟩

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

theorem source_R12 : hybridView.lookup (334,1241,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR13LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR13LLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR13LLL : native3View.lookup (334,1241,6,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1241,6,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR13LLR : native3View.lookup (334,1241,7,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1241,7,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR13RL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR13RLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR13RLR : native3View.lookup (334,1241,8,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1241,8,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (334,1241,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR14LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) (.branch (0,3) (.branch (1,1) (.branch (2,3) .done .done) .done) .done) .done))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,1241,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,14148475504056880),(0,1359848396685639),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(0,1359848396685639),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(0,1359848396685639),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨36599020431454976,[7, 0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨5705215296242688,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨29753358310230272,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,1246,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B036
