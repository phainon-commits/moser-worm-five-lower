import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0195B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def boxR00L : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def boxR00LL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 1, 3, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)
def boxR00LR : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def boxR00LRL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR00LRR : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]
def boxR00R : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def boxR00RL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def boxR00RLL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR00RLR : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]
def boxR00RR : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def boxR00RRL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR00RRR : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]
def boxR01 : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(198078657056796327,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR01L : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(198078657056796327,212227132560853208),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR01RL : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR01RLL : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RLR : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR01RR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR01RRL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 12, 1, 3, 4, 10, 11]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (2,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done) .done))))
def boxR01RRR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR02 : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(198078657056796327,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR02L : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(198078657056796327,212227132560853208),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 3, 7, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR02RL : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done
def boxR02RR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR02RRL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR02RRR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(56593902016227524,61310060517579817),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR03L : Box := [(56593902016227524,61310060517579817),(84890853024341283,113187804032455044),(198078657056796327,212227132560853208),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,61310060517579817),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR03RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR03RLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR03RLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR03RR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 1, 3, 4, 10, 11]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)
def boxR04 : Box := [(56593902016227524,61310060517579817),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04L : Box := [(56593902016227524,61310060517579817),(84890853024341283,113187804032455044),(198078657056796327,212227132560853208),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR04R : Box := [(56593902016227524,61310060517579817),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04RLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04RLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04RR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04RRL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04RRR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR01L,boxR01L),(ruleR01RLL,boxR01RLL),(ruleR01RRL,boxR01RRL),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RRR,boxR02RRR),(ruleR03L,boxR03L),(ruleR03RLL,boxR03RLL),(ruleR03RR,boxR03RR),(ruleR04L,boxR04L)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((195,228,0,0),boxR00),((195,243,0,0),boxR01),((195,243,1,0),boxR02),((195,243,2,0),boxR03),((195,243,3,0),boxR04)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((195,228,0,0),boxR00LRL),((195,228,1,0),boxR00LRR),((195,228,2,0),boxR00RLL),((195,228,3,0),boxR00RLR),((195,228,4,0),boxR00RRL),((195,228,5,0),boxR00RRR),((195,243,0,0),boxR01RLR),((195,243,1,0),boxR01RRR),((195,243,2,0),boxR02RRL),((195,243,3,0),boxR03RLR),((195,243,4,0),boxR04RLL),((195,243,5,0),boxR04RLR),((195,243,6,0),boxR04RRL),((195,243,7,0),boxR04RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 195 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 195 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 195 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 195 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem exactR00LRL : native3View.lookup (195,228,0,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,228,0,0),boxR00LRL,exactR00LRL,hit⟩
theorem exactR00LRR : native3View.lookup (195,228,1,0) = some boxR00LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,228,1,0),boxR00LRR,exactR00LRR,hit⟩
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem exactR00RLL : native3View.lookup (195,228,2,0) = some boxR00RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,228,2,0),boxR00RLL,exactR00RLL,hit⟩
theorem exactR00RLR : native3View.lookup (195,228,3,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,228,3,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem exactR00RRL : native3View.lookup (195,228,4,0) = some boxR00RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,228,4,0),boxR00RRL,exactR00RRL,hit⟩
theorem exactR00RRR : native3View.lookup (195,228,5,0) = some boxR00RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,228,5,0),boxR00RRR,exactR00RRR,hit⟩
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (195,228,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem exactR01RLR : native3View.lookup (195,243,0,0) = some boxR01RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,243,0,0),boxR01RLR,exactR01RLR,hit⟩
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)
theorem exactR01RRR : native3View.lookup (195,243,1,0) = some boxR01RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,243,1,0),boxR01RRR,exactR01RRR,hit⟩
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (195,243,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem exactR02RRL : native3View.lookup (195,243,2,0) = some boxR02RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 8 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,243,2,0),boxR02RRL,exactR02RRL,hit⟩
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (195,243,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)
theorem exactR03RLR : native3View.lookup (195,243,3,0) = some boxR03RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 9 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,243,3,0),boxR03RLR,exactR03RLR,hit⟩
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (195,243,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem exactR04RLL : native3View.lookup (195,243,4,0) = some boxR04RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 10 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,243,4,0),boxR04RLL,exactR04RLL,hit⟩
theorem exactR04RLR : native3View.lookup (195,243,5,0) = some boxR04RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 11 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,243,5,0),boxR04RLR,exactR04RLR,hit⟩
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem exactR04RRL : native3View.lookup (195,243,6,0) = some boxR04RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 12 rfl
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,243,6,0),boxR04RRL,exactR04RRL,hit⟩
theorem exactR04RRR : native3View.lookup (195,243,7,0) = some boxR04RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 13 rfl
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(195,243,7,0),boxR04RRR,exactR04RRR,hit⟩
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (195,243,3,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
end FifthStrict.CloudMiddle.Native3P0195B000
