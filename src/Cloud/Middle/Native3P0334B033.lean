import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (334,1129,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1129,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨60470977032139776,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11586617005788160,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR00LRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (334,1129,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1129,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨60470977032139776,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11586617005788160,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR00RLL : native3View.lookup (334,1129,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1129,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨60470977032139776,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11586617005788160,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR00RRL : native3View.lookup (334,1129,3,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1129,3,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨60470977032139776,[7, 0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11586617005788160,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,1129,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done .done) .done))

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (334,1135,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1135,0,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RLL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLR : native3View.lookup (334,1135,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1135,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (334,1135,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1135,2,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (334,1135,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LLL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02LLL : native3View.lookup (334,1135,3,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1135,3,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRL : native3View.lookup (334,1135,4,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1135,4,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (334,1135,5,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1135,5,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done))) .done) .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRL : native3View.lookup (334,1135,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1135,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (334,1135,7,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1135,7,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (334,1135,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03LL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR03LLL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7, 12, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR03LLR : native3View.lookup (334,1135,8,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1135,8,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR03RL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR03RLL : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR03RLR : native3View.lookup (334,1135,9,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1135,9,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(122030601222490594,123799160660497704),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,1135,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(0,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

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

theorem source_R04 : hybridView.lookup (334,1138,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(0,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (334,1138,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR06LRL : native3View.lookup (334,1138,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1138,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR06LRR : native3View.lookup (334,1138,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1138,1,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,1138,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR07LLL : native3View.lookup (334,1138,2,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1138,2,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] (.branch (2,3) (.branch (0,1) .done (.branch (2,0) (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done)) .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11301783264886259),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,1138,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(0,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(11301783264886259,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(11301783264886259,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (334,1139,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(0,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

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

theorem source_R09 : hybridView.lookup (334,1140,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(0,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,1140,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR11LRL : native3View.lookup (334,1140,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1140,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR11LRR : native3View.lookup (334,1140,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1140,1,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,1140,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR12LLL : native3View.lookup (334,1140,2,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1140,2,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR12LRL : native3View.lookup (334,1140,3,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1140,3,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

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

def boxR12R : Box := [(0,2358079250676146),(124683440379501259,125567720098504814),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,1140,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (334,1143,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1143,0,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (334,1143,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1143,1,0),boxR13RRR,exactR13RRR,hit⟩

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

theorem source_R13 : hybridView.lookup (334,1143,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14LRL : native3View.lookup (334,1143,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1143,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (334,1143,3,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1143,3,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R14 : hybridView.lookup (334,1143,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (2,3) .done (.branch (1,1) .done .done))) .done))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (334,1145,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1145,0,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (334,1145,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1145,1,0),boxR15RRR,exactR15RRR,hit⟩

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

theorem source_R15 : hybridView.lookup (334,1145,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B033
