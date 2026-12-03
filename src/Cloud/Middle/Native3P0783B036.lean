import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR00LLL : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (783,2793,7,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2793,7,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR00LRL : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (783,2793,8,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2793,8,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 8, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (783,2793,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,2794,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 8, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,2794,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR03LL : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR03LLL : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (783,2794,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2794,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 7, 4, 8, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR03LRL : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (783,2794,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2794,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,2794,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR04LL : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 7, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR04LRL : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (783,2794,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2794,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (783,2794,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2794,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 8, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,2794,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(11790396253380733,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR05L : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR05LL : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR05LLL : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (783,2849,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2849,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR05LRL : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR05LRR : native3View.lookup (783,2849,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2849,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 7, 4, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,2849,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨57381655925757440,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨13011616946243840,[9, 1, 4, 12]⟩,.terminal⟩,⟨⟨1664321165926656,[9, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,2892,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR07LL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR07LLL : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (783,2892,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2892,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (783,2892,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2892,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 7, 4, 8]⟩,.terminal⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨57381655925757440,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨13011616946243840,[9, 1, 4, 12]⟩,.terminal⟩,⟨⟨1664321165926656,[9, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,2892,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR08LL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR08LLL : Box := [(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (783,2892,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2892,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 7, 4, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 7, 8, 12]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨57381655925757440,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨13011616946243840,[9, 1, 4, 12]⟩,.terminal⟩,⟨⟨1664321165926656,[9, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,2892,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR09LLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR09LLR : native3View.lookup (783,2912,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2912,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 7, 4, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 7, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 7, 4, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (783,2912,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR10LLL : native3View.lookup (783,2912,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2912,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR10LRL : native3View.lookup (783,2912,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2912,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,2912,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]

def boxR11LL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 8, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]

def boxR11LRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 7, 4, 8, 12]⟩,(.cut 3 8 true (.side 11 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]

def boxR11RRL : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 8, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 7, 4, 8, 12]⟩,(.cut 3 8 true (.side 11 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,2918,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR12LLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 7, 8, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR12LRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 8, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR12RLL : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 7, 4, 8, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 7, 8, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR12RRL : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 7, 4, 8, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done)) .done)

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,2936,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR13LL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR13LLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 7, 8, 4, 12]⟩,(.cut 3 8 true (.side 11 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (1,3) (.branch (2,0) .done .done) .done)) .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,2936,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,2949,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 7, 4, 8, 12]⟩,(.cut 3 8 true (.side 11 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,2949,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B036
