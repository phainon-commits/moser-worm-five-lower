import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0257B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]
def boxR00L : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]
def boxR00RL : Box := [(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]
def boxR00RLL : Box := [(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]
def boxR00RLR : Box := [(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]
def boxR00RR : Box := [(56593902016227524,58951981266903670),(219301370312881648,226375608064910089),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(58951981266903670,61310060517579817),(198078657056796327,212227132560853208),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]
def boxR01L : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]
def boxR01LL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨15196642271506688,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨22536931480951296,[1, 4, 12, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨21901569515182592,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨4789262606326016,[5, 6, 0, 7, 8, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6380592525240064,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨1252595638721280,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01LR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]
def boxR01LRL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]
def boxR01LRR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]
def boxR01R : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨15196642271506688,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨22536931480951296,[1, 4, 12, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨21901569515182592,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨4789262606326016,[5, 6, 0, 7, 8, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6380592525240064,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨1252595638721280,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done
def boxR02 : Box := [(58951981266903670,61310060517579817),(198078657056796327,212227132560853208),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-1076360310941549,0)]
def boxR02L : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-1076360310941549,0)]
def boxR02LL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-1076360310941549,0)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨15196642271506688,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨22536931480951296,[1, 4, 12, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨21901569515182592,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨4789262606326016,[5, 6, 0, 7, 8, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6380592525240064,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨1252595638721280,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done
def boxR02LR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-1076360310941549,0)]
def boxR02LRL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-1076360310941549,0)]
def boxR02LRR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-1076360310941549,0)]
def boxR02R : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-1076360310941549,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨15196642271506688,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨22536931480951296,[1, 4, 12, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨21901569515182592,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨4789262606326016,[5, 6, 0, 7, 8, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6380592525240064,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨1252595638721280,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RR,boxR00RR),(ruleR01LL,boxR01LL),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02R,boxR02R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((257,936,1,0),boxR00),((257,941,0,0),boxR01),((257,941,1,0),boxR02)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((257,936,5,0),boxR00RLL),((257,936,6,0),boxR00RLR),((257,941,0,0),boxR01LRL),((257,941,1,0),boxR01LRR),((257,941,2,0),boxR02LRL),((257,941,3,0),boxR02LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 257 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 257 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 257 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 257 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem exactR00RLL : native3View.lookup (257,936,5,0) = some boxR00RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(257,936,5,0),boxR00RLL,exactR00RLL,hit⟩
theorem exactR00RLR : native3View.lookup (257,936,6,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(257,936,6,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (257,936,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem exactR01LRL : native3View.lookup (257,941,0,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(257,941,0,0),boxR01LRL,exactR01LRL,hit⟩
theorem exactR01LRR : native3View.lookup (257,941,1,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(257,941,1,0),boxR01LRR,exactR01LRR,hit⟩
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
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (257,941,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem exactR02LRL : native3View.lookup (257,941,2,0) = some boxR02LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(257,941,2,0),boxR02LRL,exactR02LRL,hit⟩
theorem exactR02LRR : native3View.lookup (257,941,3,0) = some boxR02LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(257,941,3,0),boxR02LRR,exactR02LRR,hit⟩
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (257,941,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
end FifthStrict.CloudMiddle.Native3P0257B001
