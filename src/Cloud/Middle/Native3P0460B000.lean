import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0460B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(113187804032455044,141484755040568805),(219301370312881648,222838489188895868),(0,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def boxR00L : Box := [(0,18864634005409174),(113187804032455044,141484755040568805),(219301370312881648,222838489188895868),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def boxR00LL : Box := [(0,18864634005409174),(113187804032455044,141484755040568805),(219301370312881648,222838489188895868),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR00LLL : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def boxR00LLR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 12, 1, 4, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(0,18864634005409174),(113187804032455044,141484755040568805),(219301370312881648,222838489188895868),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 4, 7, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)
def boxR00R : Box := [(0,18864634005409174),(113187804032455044,141484755040568805),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 4, 10]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,34443529950129554),(-43515148693940453,-21757574346970227),(-8610882487532389,0)]
def boxR01L : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-43515148693940453,-21757574346970227),(-8610882487532389,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 12, 1, 6]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-43515148693940453,-21757574346970227),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(-8610882487532389,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 1, 6, 7]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,0),(0,34443529950129554),(-21757574346970227,0),(-8610882487532389,0)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,0)]
def boxR02LL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,0)]
def boxR02LLL : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,0)]
def boxR02LLR : Box := [(56593902016227524,75458536021636699),(113187804032455044,141484755040568805),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,0)]
def boxR02LR : Box := [(56593902016227524,75458536021636699),(141484755040568805,169781706048682566),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(-8610882487532389,0)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 12, 9, 1, 3, 6, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) (.branch (2,1) .done (.branch (2,0) .done .done)) .done) .done)
def boxR02R : Box := [(56593902016227524,75458536021636699),(113187804032455044,169781706048682566),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-21757574346970227,0),(-8610882487532389,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 12, 9, 1, 3, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLR,boxR00LLR),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((460,42,0,0),boxR00),((460,75,0,0),boxR01),((460,75,1,0),boxR02)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((460,42,0,0),boxR00LLL),((460,75,0,0),boxR02LLL),((460,75,1,0),boxR02LLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 460 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 460 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 460 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 460 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem exactR00LLL : native3View.lookup (460,42,0,0) = some boxR00LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(460,42,0,0),boxR00LLL,exactR00LLL,hit⟩
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (460,42,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (460,75,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem exactR02LLL : native3View.lookup (460,75,0,0) = some boxR02LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(460,75,0,0),boxR02LLL,exactR02LLL,hit⟩
theorem exactR02LLR : native3View.lookup (460,75,1,0) = some boxR02LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(460,75,1,0),boxR02LLR,exactR02LLR,hit⟩
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (460,75,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
end FifthStrict.CloudMiddle.Native3P0460B000
