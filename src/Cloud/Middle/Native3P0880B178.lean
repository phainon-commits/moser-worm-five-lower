import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B178
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (880,20189,19,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,19,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (880,20189,20,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,20,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR00RLL : native3View.lookup (880,20189,21,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,21,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR00RRL : native3View.lookup (880,20189,22,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,22,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,20189,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (880,20189,23,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,23,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR01LRL : native3View.lookup (880,20189,24,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,24,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (880,20189,25,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,25,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,20189,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (880,20189,26,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,26,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (880,20189,27,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,27,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,20189,7,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (880,20190,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (880,20190,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (880,20190,2,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,2,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (880,20190,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,3,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (880,20190,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR03RRL : native3View.lookup (880,20190,5,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,5,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,20190,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (880,20190,6,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,6,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (880,20190,7,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,7,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,20190,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (880,20190,8,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,8,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (880,20190,9,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,9,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (880,20190,10,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,10,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (880,20190,11,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,11,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (880,20190,12,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,12,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (880,20190,13,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,13,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,1) (.branch (2,0) (.branch (1,1) .done (.branch (0,1) .done .done)) .done) .done))

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,20190,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (880,20190,14,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,14,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (880,20190,15,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,15,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (880,20190,16,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,16,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (880,20190,17,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,17,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,20190,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (880,20190,18,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,18,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (880,20190,19,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,19,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,20190,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (880,20190,20,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,20,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (880,20190,21,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,21,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (880,20190,22,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,22,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩] (.branch (2,3) (.branch (0,1) .done (.branch (1,1) .done .done)) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (880,20190,23,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,23,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (880,20190,24,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,24,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,20190,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (880,20190,25,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,25,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (880,20190,26,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,26,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (880,20190,27,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,27,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (880,20190,28,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,28,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,20190,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (880,20190,29,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,29,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (880,20190,30,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,30,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (880,20190,31,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,31,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (880,20190,32,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20190,32,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,20190,7,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (880,20192,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (880,20192,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (880,20192,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (880,20192,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,20192,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (880,20192,4,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,4,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (880,20192,5,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,5,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (880,20192,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (880,20192,6,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,6,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (880,20192,7,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,7,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (880,20192,8,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,8,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (880,20192,9,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,9,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,20192,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (880,20192,10,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,10,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (880,20192,11,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,11,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (880,20192,12,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,12,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (880,20192,13,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,13,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,20192,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (880,20192,14,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,14,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (880,20192,15,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,15,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (880,20192,16,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,16,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (880,20192,17,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20192,17,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨54481784236474880,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6399558046690560,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5682846025570560,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3477976662297344,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1374861110103296,[7, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨640567956791296,[2, 7, 3, 8, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,20192,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B178
