import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0350B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,5439393586742556),(0,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,4305441243766194)]

def boxR00LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (350,407,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,407,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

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

def boxR00R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (350,407,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-5439393586742557,0),(10763603109415485,11839963420357033),(0,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(0,5439393586742556),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,5439393586742556),(0,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,4305441243766194)]

def boxR01RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (350,409,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,409,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (350,409,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-5439393586742557,0),(10763603109415485,11839963420357033),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (350,409,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR03L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR03LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR03LLL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) (.branch (0,1) (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done)) .done) .done))

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR03LRL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR03LRL : native3View.lookup (350,440,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,440,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR03LRR : native3View.lookup (350,440,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,440,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (350,440,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388)]

def boxR04L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR04LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,0) .done .done))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal)) .terminal)⟩] (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (0,0) .done .done) .done)) .done))) .done))

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR04RL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR04RLL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR04RLR : native3View.lookup (350,440,2,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,440,2,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (350,440,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388)]

def boxR05L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR05LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR05LRL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

theorem exactR05LRL : native3View.lookup (350,440,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,440,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR05RLL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR05RLL : native3View.lookup (350,440,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,440,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR05RLR : native3View.lookup (350,440,5,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,440,5,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR05RRL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR05RRL : native3View.lookup (350,440,6,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,440,6,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR05RRR : native3View.lookup (350,440,7,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,440,7,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (350,440,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR06L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR06LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR06LRL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR06LRR : native3View.lookup (350,441,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,441,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (350,441,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388)]

def boxR07L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR07LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal)) .terminal)⟩] (.branch (1,0) .done (.branch (2,0) .done .done))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR07RLL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR07RLR : native3View.lookup (350,441,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,441,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (350,441,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388)]

def boxR08L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR08LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR08LLL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

theorem exactR08LLL : native3View.lookup (350,441,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,441,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR08LRL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

theorem exactR08LRL : native3View.lookup (350,441,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,441,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

theorem exactR08LRR : native3View.lookup (350,441,4,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,441,4,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR08RLL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR08RLL : native3View.lookup (350,441,5,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,441,5,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR08RLR : native3View.lookup (350,441,6,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,441,6,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR08RRL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR08RRL : native3View.lookup (350,441,7,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,441,7,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR08RRR : native3View.lookup (350,441,8,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,441,8,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (350,441,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR09LL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR09LLL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (350,444,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,444,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR09LLR : native3View.lookup (350,444,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,444,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR09LRL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (350,444,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,444,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (350,444,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,444,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (350,444,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR10LL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR10LLL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10LLR : native3View.lookup (350,444,4,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,444,4,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR10LRL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10LRR : native3View.lookup (350,444,5,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,444,5,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR10RL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR10RRL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (350,444,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR11L : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR11LL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) .done .done))) .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR11LRL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR11LRL : native3View.lookup (350,444,6,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,444,6,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]

def boxR11RL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]

def boxR11RRL : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR11RRL : native3View.lookup (350,444,7,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,444,7,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (350,444,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR12RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(8610882487532388,9687242798473936),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done)

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done))

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (350,449,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(3399620991714097,4079545190056917),(8610882487532388,9687242798473936),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(3399620991714097,4079545190056917),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(3399620991714097,4079545190056917),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (350,450,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def boxR14LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def boxR14LLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14LLL : native3View.lookup (350,518,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,518,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14LLR : native3View.lookup (350,518,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,518,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def boxR14LRL : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14LRL : native3View.lookup (350,518,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,518,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14LRR : native3View.lookup (350,518,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,518,3,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR14RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR14RLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14RLR : native3View.lookup (350,518,4,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,518,4,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR14RRL : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14RRR : native3View.lookup (350,518,5,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,518,5,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (350,518,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR15RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR15RLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) .done .done))) .done)

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR15RLR : native3View.lookup (350,518,6,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,518,6,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done))) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (350,518,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0350B002
