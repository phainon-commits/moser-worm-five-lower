import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0739B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def boxR00L : Box := [(66026219018932111,68384298269608258),(325414936593308252,332489174345336692),(222838489188895868,224607048626902978),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 5, 10]⟩,.terminal⟩] .done
def boxR00R : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def boxR00RL : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(0,1076360310941548)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00RR : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,1076360310941548)]
def boxR00RRL : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,1076360310941548)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 5, 10]⟩,.terminal⟩] .done
def boxR00RRR : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,1076360310941548)]
def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 5, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(66026219018932111,68384298269608258),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def boxR01L : Box := [(66026219018932111,68384298269608258),(325414936593308252,332489174345336692),(222838489188895868,224607048626902978),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 5, 10]⟩,.terminal⟩] .done
def boxR01R : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def boxR01RL : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def boxR01RLL : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(0,1076360310941548)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR01RLR : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,1076360310941548)]
def boxR01RR : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def boxR01RRL : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(0,1076360310941548)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR01RRR : Box := [(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,1076360310941548)]
def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 1, 5, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(0,4305441243766194)]
def boxR02L : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,4305441243766194)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(0,4305441243766194)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done) .done)
def boxR03 : Box := [(56593902016227524,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(0,4305441243766194)]
def boxR03L : Box := [(56593902016227524,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,4305441243766194)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 7, 1, 3, 4, 10]⟩,(.cut 2 5 true (.side 7 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR03R : Box := [(56593902016227524,66026219018932111),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(0,4305441243766194)]
def boxR03RL : Box := [(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(0,4305441243766194)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(0,4305441243766194)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)) .done))
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RRL,boxR00RRL),(ruleR00RRR,boxR00RRR),(ruleR01L,boxR01L),(ruleR01RLL,boxR01RLL),(ruleR01RRL,boxR01RRL),(ruleR01RRR,boxR01RRR),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RR,boxR03RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((739,295,0,0),boxR00),((739,295,1,0),boxR01),((739,440,0,0),boxR02),((739,440,1,0),boxR03)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((739,295,0,0),boxR01RLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 739 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 739 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 739 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 739 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)
theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (739,295,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem exactR01RLR : native3View.lookup (739,295,0,0) = some boxR01RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(739,295,0,0),boxR01RLR,exactR01RLR,hit⟩
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)
theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (739,295,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (739,440,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (739,440,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0739B000
