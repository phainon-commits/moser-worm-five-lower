import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0336B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,21757574346970226),(-17221764975064777,0)]
def boxR00L : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR00LL : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR00LRL : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR00LRR : Box := [(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR00R : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,21757574346970226),(-17221764975064777,0)]
def boxR01L : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def boxR01RL : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 11, 4]⟩,.terminal⟩] .done
def boxR01RR : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(28296951008113761,56593902016227522),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,61310060517579817),(141484755040568805,169781706048682566),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,21757574346970226),(-17221764975064777,0)]
def boxR02L : Box := [(56593902016227524,61310060517579817),(141484755040568805,169781706048682566),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR02LL : Box := [(56593902016227524,61310060517579817),(141484755040568805,169781706048682566),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 3, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR02LR : Box := [(56593902016227524,61310060517579817),(141484755040568805,169781706048682566),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR02LRL : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) .done .done)
def boxR02LRR : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR02R : Box := [(56593902016227524,61310060517579817),(141484755040568805,169781706048682566),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR),(ruleR02LL,boxR02LL),(ruleR02LRL,boxR02LRL),(ruleR02R,boxR02R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((336,247,0,0),boxR00),((336,247,1,0),boxR01),((336,247,2,0),boxR02)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((336,247,0,0),boxR00LRL),((336,247,1,0),boxR00LRR),((336,247,2,0),boxR02LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 336 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 336 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 336 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 336 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem exactR00LRL : native3View.lookup (336,247,0,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(336,247,0,0),boxR00LRL,exactR00LRL,hit⟩
theorem exactR00LRR : native3View.lookup (336,247,1,0) = some boxR00LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(336,247,1,0),boxR00LRR,exactR00LRR,hit⟩
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (336,247,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (336,247,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)
theorem exactR02LRR : native3View.lookup (336,247,2,0) = some boxR02LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(336,247,2,0),boxR02LRR,exactR02LRR,hit⟩
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (336,247,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
end FifthStrict.CloudMiddle.Native3P0336B000
