import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception25
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]

def boxWholeL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195)]

def boxWholeLL : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(5439393586742556,6119317785085375),(-8610882487532389,-4305441243766195)]

def ruleWholeLL : FullHigh.Rule := .corner [⟨⟨19779192422431488,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨33165702139752704,[2, 10, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨19112699475743744,[0, 2, 10, 11]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done))

theorem geometryWholeLL : EfficientHigh.check ruleWholeLL boxWholeLL = true := by decide +kernel

theorem areaWholeLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLL boxWholeLL).symm.trans geometryWholeLL) hit

def boxWholeLR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(6119317785085375,6799241983428195),(-8610882487532389,-4305441243766195)]

def ruleWholeLR : FullHigh.Rule := .corner [⟨⟨20152608365126400,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨33092016953529088,[2, 10, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨18812968719272448,[0, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryWholeLR : EfficientHigh.check ruleWholeLR boxWholeLR = true := by decide +kernel

theorem areaWholeLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLR boxWholeLR).symm.trans geometryWholeLR) hit

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeL 7 hit with left | right
  · exact areaWholeLL p w left
  · exact areaWholeLR p w right

def boxWholeR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-17221764975064777,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195)]

def ruleWholeR : FullHigh.Rule := .corner [⟨⟨20152608365126400,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨33092016953529088,[2, 10, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨18812968719272448,[0, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryWholeR : EfficientHigh.check ruleWholeR boxWholeR = true := by decide +kernel

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeR boxWholeR).symm.trans geometryWholeR) hit

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 7 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : native3View.lookup (784,12437,1,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception25
