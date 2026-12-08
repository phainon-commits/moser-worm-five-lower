import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0000B062
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def boxR00L : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def boxR00LL : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done
def boxR00LR : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def boxR00LRL : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def boxR00LRR : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨3971006345036032,[0, 5, 2, 1, 4]⟩,.terminal⟩,⟨⟨4145469795991808,[6, 1, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨1797778916617472,[6, 1, 11, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨23936456455288576,[0, 5, 2, 6, 1]⟩,.terminal⟩,⟨⟨38206882524994048,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR00R : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨3971006345036032,[0, 5, 2, 1, 4]⟩,.terminal⟩,⟨⟨4145469795991808,[6, 1, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨1797778916617472,[6, 1, 11, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨23936456455288576,[0, 5, 2, 6, 1]⟩,.terminal⟩,⟨⟨38206882524994048,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR01 : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01L : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨18369719121571072,[5, 1, 11, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1121374324112896,[9, 5, 10, 1, 11, 7, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨761121024809472,[0, 5, 2, 1, 7]⟩,.terminal⟩,⟨⟨24620549685508096,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨27013439663648256,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨171390218278144,[2, 1, 11, 7, 4, 0]⟩,.terminal⟩] (.branch (2,3) (.branch (1,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done)
def boxR01R : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR02L : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR02LL : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done
def boxR02LR : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨18369719121571072,[5, 1, 11, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1121374324112896,[9, 5, 10, 1, 11, 7, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨761121024809472,[0, 5, 2, 1, 7]⟩,.terminal⟩,⟨⟨24620549685508096,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨27013439663648256,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨171390218278144,[2, 1, 11, 7, 4, 0]⟩,.terminal⟩] .done
def boxR02R : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRR,boxR00LRR),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((0,12353,2,0),boxR00),((0,12417,0,0),boxR01),((0,12417,1,0),boxR02)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((0,12353,1,0),boxR00LRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 0 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 0 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 0 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 0 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem exactR00LRL : native3View.lookup (0,12353,1,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12353,1,0),boxR00LRL,exactR00LRL,hit⟩
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (0,12353,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (0,12417,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (0,12417,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
end FifthStrict.CloudMiddle.Native3P0000B062
