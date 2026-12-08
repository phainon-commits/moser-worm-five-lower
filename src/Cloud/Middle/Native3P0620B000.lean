import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0620B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR00L : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨37089020954627584,[2, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨12059000711825664,[4, 0, 2, 7, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22909572371474688,[7, 1, 5, 4, 0]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def boxR00R : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR01L : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR01LL : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def boxR01LLL : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)
def boxR01LLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01LR : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR01LRL : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR01LRR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def boxR01R : Box := [(9432317002704587,14148475504056880),(254672559073023850,268821034577080730),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 3, 1, 5, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)
def boxR02 : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]
def boxR02L : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 3, 1, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done))
def boxR02R : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨18194599844314368,[5, 12, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨33523059287574016,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨15328459443258624,[0, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨5011475462780928,[0, 7, 1, 4]⟩,.terminal⟩] (.branch (2,0) .done .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01LLL,boxR01LLL),(ruleR01LLR,boxR01LLR),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((620,95,0,0),boxR00),((620,105,0,0),boxR01),((620,148,0,0),boxR02)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((620,105,0,0),boxR01LRL),((620,105,1,0),boxR01LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 620 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 620 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 620 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 620 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (620,95,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem exactR01LRL : native3View.lookup (620,105,0,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(620,105,0,0),boxR01LRL,exactR01LRL,hit⟩
theorem exactR01LRR : native3View.lookup (620,105,1,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(620,105,1,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (620,105,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (620,148,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
end FifthStrict.CloudMiddle.Native3P0620B000
