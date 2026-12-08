import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0415B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR00L : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR00LL : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨9191993111374336,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨23101229144567808,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨17920097748973312,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨4760792897238784,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨15419973721193728,[5, 6, 0, 7, 8, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1663507414579968,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR00LR : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR00LRL : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR00LRR : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨9191993111374336,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨23101229144567808,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨17920097748973312,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨4760792897238784,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨15419973721193728,[5, 6, 0, 7, 8, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1663507414579968,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨9191993111374336,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨23101229144567808,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨17920097748973312,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨4760792897238784,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨15419973721193728,[5, 6, 0, 7, 8, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1663507414579968,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR01LL : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨9191993111374336,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨23101229144567808,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨17920097748973312,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨4760792897238784,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨15419973721193728,[5, 6, 0, 7, 8, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1663507414579968,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01LR : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR01LRL : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR01LRR : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨9191993111374336,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨23101229144567808,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨17920097748973312,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨4760792897238784,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨15419973721193728,[5, 6, 0, 7, 8, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1663507414579968,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨9191993111374336,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨23101229144567808,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨17920097748973312,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨4760792897238784,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨15419973721193728,[5, 6, 0, 7, 8, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1663507414579968,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR02L : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR02LL : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR02LLL : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR02LLR : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨27814869125647616,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨29695741586418176,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7761363097926912,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨6785620227935232,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done
def boxR02LR : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨27814869125647616,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨29695741586418176,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7761363097926912,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨6785620227935232,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done
def boxR02R : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨27814869125647616,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨29695741586418176,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7761363097926912,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨6785620227935232,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,66026219018932111),(198078657056796327,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR03L : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR03LL : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR03LLL : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def boxR03LLR : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨27814869125647616,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨29695741586418176,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7761363097926912,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨6785620227935232,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done
def boxR03LR : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨27814869125647616,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨29695741586418176,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7761363097926912,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨6785620227935232,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨27814869125647616,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨29695741586418176,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7761363097926912,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨6785620227935232,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRR,boxR00LRR),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01LRR,boxR01LRR),(ruleR01R,boxR01R),(ruleR02LLR,boxR02LLR),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03LLR,boxR03LLR),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((415,30,0,0),boxR00),((415,30,1,0),boxR01),((415,32,0,0),boxR02),((415,32,1,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((415,30,0,0),boxR00LRL),((415,30,1,0),boxR01LRL),((415,32,0,0),boxR02LLL),((415,32,1,0),boxR03LLL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 415 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 415 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 415 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 415 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem exactR00LRL : native3View.lookup (415,30,0,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(415,30,0,0),boxR00LRL,exactR00LRL,hit⟩
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (415,30,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem exactR01LRL : native3View.lookup (415,30,1,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(415,30,1,0),boxR01LRL,exactR01LRL,hit⟩
theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (415,30,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem exactR02LLL : native3View.lookup (415,32,0,0) = some boxR02LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(415,32,0,0),boxR02LLL,exactR02LLL,hit⟩
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (415,32,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem exactR03LLL : native3View.lookup (415,32,1,0) = some boxR03LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(415,32,1,0),boxR03LLL,exactR03LLL,hit⟩
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (415,32,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0415B000
