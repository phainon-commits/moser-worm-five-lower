import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0081B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]
def boxR00L : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(9518938776799473,10198862975142293),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨39138032572572160,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨18350998994692864,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨14568562470662912,[10, 3, 4, 12, 0, 8, 5]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done))
def boxR01 : Box := [(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,8159090380113834),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-7034662970205376,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8490681773765841,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6659449710562660),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 7]⟩,(.rotate 5 .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01,boxR01),(ruleR02,boxR02)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((81,200,3,0),boxR00),((81,225,0,0),boxR01),((81,272,7,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 81 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 81 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (81,200,3,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (81,225,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (81,272,7,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
end FifthStrict.CloudMiddle.LateFirstP0081B001
