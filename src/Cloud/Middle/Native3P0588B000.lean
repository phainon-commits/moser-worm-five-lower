import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0588B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR00L : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done
def boxR00R : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR00RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 6]⟩,.terminal⟩] .done
def boxR00RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR00RRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def boxR00RRR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR01L : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR01LL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def boxR01LLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done
def boxR01LLR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 5, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR01LRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def boxR01LRR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR01RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done
def boxR01RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR01RRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def boxR01RRR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR02 : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR02L : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR02LL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def boxR02LLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR02LLR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 5, 6, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR02LR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR02LRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR02LRR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR02RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR02RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)
def boxR03 : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR03L : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def boxR03LL : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 8, 3, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done
def boxR03LR : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done
def boxR03R : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR03RL : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def boxR03RLL : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def boxR03RLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 3, 1, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR03RRL : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR03RRR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RRR,boxR00RRR),(ruleR01LLL,boxR01LLL),(ruleR01LLR,boxR01LLR),(ruleR01LRR,boxR01LRR),(ruleR01RL,boxR01RL),(ruleR02LLL,boxR02LLL),(ruleR02LLR,boxR02LLR),(ruleR02LRL,boxR02LRL),(ruleR02LRR,boxR02LRR),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR),(ruleR03LL,boxR03LL),(ruleR03LR,boxR03LR),(ruleR03RLL,boxR03RLL),(ruleR03RLR,boxR03RLR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((588,74,0,0),boxR00),((588,74,1,0),boxR01),((588,74,2,0),boxR02),((588,86,0,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((588,74,0,0),boxR00RRL),((588,74,1,0),boxR01LRL),((588,74,2,0),boxR01RRL),((588,74,3,0),boxR01RRR),((588,86,0,0),boxR03RRL),((588,86,1,0),boxR03RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 588 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 588 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 588 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 588 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem exactR00RRL : native3View.lookup (588,74,0,0) = some boxR00RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(588,74,0,0),boxR00RRL,exactR00RRL,hit⟩
theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (588,74,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem exactR01LRL : native3View.lookup (588,74,1,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(588,74,1,0),boxR01LRL,exactR01LRL,hit⟩
theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem exactR01RRL : native3View.lookup (588,74,2,0) = some boxR01RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(588,74,2,0),boxR01RRL,exactR01RRL,hit⟩
theorem exactR01RRR : native3View.lookup (588,74,3,0) = some boxR01RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(588,74,3,0),boxR01RRR,exactR01RRR,hit⟩
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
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
theorem source_R01 : hybridView.lookup (588,74,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)
theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (588,74,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)
theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem exactR03RRL : native3View.lookup (588,86,0,0) = some boxR03RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(588,86,0,0),boxR03RRL,exactR03RRL,hit⟩
theorem exactR03RRR : native3View.lookup (588,86,1,0) = some boxR03RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(588,86,1,0),boxR03RRR,exactR03RRR,hit⟩
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (588,86,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0588B000
