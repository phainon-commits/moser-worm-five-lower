import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0009B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-19037877553598949,-16318180760227671),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR00L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-19037877553598949,-16318180760227671),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨43845398785309696,[3, 4, 0, 8, 2, 5, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28212195252618240,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done
def boxR00R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-19037877553598949,-16318180760227671),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 5, 1, 3, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def boxR01L : Box := [(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 4]⟩,(.cut 3 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))
def boxR02 : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def boxR02L : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def boxR02LL : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done
def boxR02LR : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]
def boxR02LRL : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02LRR : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def boxR02R : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 4]⟩,(.cut 3 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done)) .done))
def boxR03 : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def boxR03L : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def boxR03LL : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03LR : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]
def boxR03LRL : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03LRR : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]
def boxR03RL : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]
def boxR03RRL : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03RRR : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,28296951008113761),(-10878787173485114,0),(0,2152720621883097),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04L : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,14148475504056880),(-10878787173485114,0),(0,2152720621883097),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04LL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04LLL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04LLR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨36848531847737600,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨11495642308709376,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12665806615675392,[0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨11047613265805568,[4, 0, 8, 2, 5, 1, 3]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR04LR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨36848531847737600,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨11495642308709376,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12665806615675392,[0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨11047613265805568,[4, 0, 8, 2, 5, 1, 3]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-10878787173485114,0),(0,2152720621883097),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 3, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02LRL,boxR02LRL),(ruleR02R,boxR02R),(ruleR03LL,boxR03LL),(ruleR03LRL,boxR03LRL),(ruleR03LRR,boxR03LRR),(ruleR03RL,boxR03RL),(ruleR03RRL,boxR03RRL),(ruleR03RRR,boxR03RRR),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((9,96,0,0),boxR00),((9,116,0,0),boxR01),((9,116,1,0),boxR02),((9,116,2,0),boxR03),((9,157,0,0),boxR04)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((9,116,0,0),boxR02LRR),((9,157,0,0),boxR04LLL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 9 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 9 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 9 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 9 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
theorem source_R00 : hybridView.lookup (9,96,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (9,116,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)
theorem exactR02LRR : native3View.lookup (9,116,0,0) = some boxR02LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(9,116,0,0),boxR02LRR,exactR02LRR,hit⟩
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (9,116,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)
theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)
theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)
theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (9,116,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem exactR04LLL : native3View.lookup (9,157,0,0) = some boxR04LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(9,157,0,0),boxR04LLL,exactR04LLL,hit⟩
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (9,157,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
end FifthStrict.CloudMiddle.Native3P0009B000
