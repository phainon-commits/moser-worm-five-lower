import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B090
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (270,8444,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8444,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,8444,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,8444,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,8444,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR03RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR03RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,8444,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (270,8447,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8447,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,8447,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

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

def boxR05R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (270,8447,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LRL : native3View.lookup (270,8447,1,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8447,1,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

def boxR06R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (270,8447,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (270,8447,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8447,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done)

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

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

def boxR07R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (270,8447,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R08 : hybridView.lookup (270,8447,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR09RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR09RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,3537118876014220),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (270,8447,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨49470110965383936,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2665506754978048,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨19921976317565952,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,3537118876014220),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,8451,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨49470110965383936,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2665506754978048,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨19921976317565952,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨49470110965383936,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2665506754978048,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨19921976317565952,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (270,8451,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8451,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,8451,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,8451,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨49470110965383936,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2665506754978048,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨19921976317565952,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR13LRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,3537118876014220),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,8451,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨49470110965383936,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2665506754978048,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨19921976317565952,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR14LRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,3537118876014220),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,8451,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨49717556225534208,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20389471610840576,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1950566201553152,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (270,8452,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8452,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,8452,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B090
