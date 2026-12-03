import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0783B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(0,3537118876014220),(-21757574346970227,-16318180760227671),(3935133665125580,7224490054787013),(-27196967933712784,-21757574346970227),(8610882487532388,9966244758557212),(-7479166181771017,-6799241983428197),(4305441243766194,5381801554707742)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (783,3029,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,1026019434594772),(-16318180760227671,-13658207822810817),(2909524958816825,3384065288385183),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (783,3067,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,5305678314021330),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR02RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLL : EfficientHigh.check ruleR02RLRLL boxR02RLRLL = true := by decide +kernel

theorem areaR02RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLL boxR02RLRLL).symm.trans geometryR02RLRLL) hit

def boxR02RLRLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR02RLRLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02RLRLRLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR02RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRLL : EfficientHigh.check ruleR02RLRLRLL boxR02RLRLRLL = true := by decide +kernel

theorem areaR02RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLL boxR02RLRLRLL).symm.trans geometryR02RLRLRLL) hit

def boxR02RLRLRLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR02RLRLRLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR02RLRLRLRL : EfficientHigh.check ruleR02RLRLRLRL boxR02RLRLRLRL = true := by decide +kernel

theorem areaR02RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLRL boxR02RLRLRLRL).symm.trans geometryR02RLRLRLRL) hit

def boxR02RLRLRLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR02RLRLRLRRL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR02RLRLRLRRLL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR02RLRLRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 4, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR02RLRLRLRRLL : EfficientHigh.check ruleR02RLRLRLRRLL boxR02RLRLRLRRLL = true := by decide +kernel

theorem areaR02RLRLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLRRLL boxR02RLRLRLRRLL).symm.trans geometryR02RLRLRLRRLL) hit

def boxR02RLRLRLRRLR : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR02RLRLRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRLRRLR : EfficientHigh.check ruleR02RLRLRLRRLR boxR02RLRLRLRRLR = true := by decide +kernel

theorem areaR02RLRLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLRRLR boxR02RLRLRLRRLR).symm.trans geometryR02RLRLRLRRLR) hit

theorem areaR02RLRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLRLRRL 8 hit with left | right
  · exact areaR02RLRLRLRRLL p w left
  · exact areaR02RLRLRLRRLR p w right

def boxR02RLRLRLRRR : Box := [(10611356628042660,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRLRRR : EfficientHigh.check ruleR02RLRLRLRRR boxR02RLRLRLRRR = true := by decide +kernel

theorem areaR02RLRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRLRRR boxR02RLRLRLRRR).symm.trans geometryR02RLRLRLRRR) hit

theorem areaR02RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLRLRR 0 hit with left | right
  · exact areaR02RLRLRLRRL p w left
  · exact areaR02RLRLRLRRR p w right

theorem areaR02RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLRLR 6 hit with left | right
  · exact areaR02RLRLRLRL p w left
  · exact areaR02RLRLRLRR p w right

theorem areaR02RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLRL 7 hit with left | right
  · exact areaR02RLRLRLL p w left
  · exact areaR02RLRLRLR p w right

def boxR02RLRLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLRR : EfficientHigh.check ruleR02RLRLRR boxR02RLRLRR = true := by decide +kernel

theorem areaR02RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLRR boxR02RLRLRR).symm.trans geometryR02RLRLRR) hit

theorem areaR02RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLR 8 hit with left | right
  · exact areaR02RLRLRL p w left
  · exact areaR02RLRLRR p w right

theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRL 7 hit with left | right
  · exact areaR02RLRLL p w left
  · exact areaR02RLRLR p w right

def boxR02RLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR02RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRL : EfficientHigh.check ruleR02RLRRL boxR02RLRRL = true := by decide +kernel

theorem areaR02RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRL boxR02RLRRL).symm.trans geometryR02RLRRL) hit

def boxR02RLRRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR02RLRRRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02RLRRRLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR02RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRLL : EfficientHigh.check ruleR02RLRRRLL boxR02RLRRRLL = true := by decide +kernel

theorem areaR02RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLL boxR02RLRRRLL).symm.trans geometryR02RLRRRLL) hit

def boxR02RLRRRLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR02RLRRRLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RLRRRLRL : EfficientHigh.check ruleR02RLRRRLRL boxR02RLRRRLRL = true := by decide +kernel

theorem areaR02RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLRL boxR02RLRRRLRL).symm.trans geometryR02RLRRRLRL) hit

def boxR02RLRRRLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR02RLRRRLRRL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR02RLRRRLRRLL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR02RLRRRLRRLLL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,538180155470774)]

def boxR02RLRRRLRRLLLL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,3794913190007475),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,538180155470774)]

def ruleR02RLRRRLRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRLRRLLLL : EfficientHigh.check ruleR02RLRRRLRRLLLL boxR02RLRRRLRRLLLL = true := by decide +kernel

theorem areaR02RLRRRLRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLRRLLLL boxR02RLRRRLRRLLLL).symm.trans geometryR02RLRRRLRRLLLL) hit

def boxR02RLRRRLRRLLLR : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(3794913190007475,7589826380014950),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,538180155470774)]

def ruleR02RLRRRLRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 4, 8, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RLRRRLRRLLLR : EfficientHigh.check ruleR02RLRRRLRRLLLR boxR02RLRRRLRRLLLR = true := by decide +kernel

theorem areaR02RLRRRLRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLRRLLLR boxR02RLRRRLRRLLLR).symm.trans geometryR02RLRRRLRRLLLR) hit

theorem areaR02RLRRRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRRLRRLLL 4 hit with left | right
  · exact areaR02RLRRRLRRLLLL p w left
  · exact areaR02RLRRRLRRLLLR p w right

def boxR02RLRRRLRRLLR : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(538180155470774,1076360310941548)]

def ruleR02RLRRRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRLRRLLR : EfficientHigh.check ruleR02RLRRRLRRLLR boxR02RLRRRLRRLLR = true := by decide +kernel

theorem areaR02RLRRRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLRRLLR boxR02RLRRRLRRLLR).symm.trans geometryR02RLRRRLRRLLR) hit

theorem areaR02RLRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRRLRRLL 8 hit with left | right
  · exact areaR02RLRRRLRRLLL p w left
  · exact areaR02RLRRRLRRLLR p w right

def boxR02RLRRRLRRLR : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR02RLRRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRLRRLR : EfficientHigh.check ruleR02RLRRRLRRLR boxR02RLRRRLRRLR = true := by decide +kernel

theorem areaR02RLRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLRRLR boxR02RLRRRLRRLR).symm.trans geometryR02RLRRRLRRLR) hit

theorem areaR02RLRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRRLRRL 8 hit with left | right
  · exact areaR02RLRRRLRRLL p w left
  · exact areaR02RLRRRLRRLR p w right

def boxR02RLRRRLRRR : Box := [(10611356628042660,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRLRRR : EfficientHigh.check ruleR02RLRRRLRRR boxR02RLRRRLRRR = true := by decide +kernel

theorem areaR02RLRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRLRRR boxR02RLRRRLRRR).symm.trans geometryR02RLRRRLRRR) hit

theorem areaR02RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRRLRR 0 hit with left | right
  · exact areaR02RLRRRLRRL p w left
  · exact areaR02RLRRRLRRR p w right

theorem areaR02RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRRLR 6 hit with left | right
  · exact areaR02RLRRRLRL p w left
  · exact areaR02RLRRRLRR p w right

theorem areaR02RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRRL 7 hit with left | right
  · exact areaR02RLRRRLL p w left
  · exact areaR02RLRRRLR p w right

def boxR02RLRRRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRRR : EfficientHigh.check ruleR02RLRRRR boxR02RLRRRR = true := by decide +kernel

theorem areaR02RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRRR boxR02RLRRRR).symm.trans geometryR02RLRRRR) hit

theorem areaR02RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRR 8 hit with left | right
  · exact areaR02RLRRRL p w left
  · exact areaR02RLRRRR p w right

theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRR 7 hit with left | right
  · exact areaR02RLRRL p w left
  · exact areaR02RLRRR p w right

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 5 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(11790396253380733,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(0,7589826380014950),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (783,3067,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,4710123177066661),(-10878787173485114,-5439393586742557),(0,6469557774146390),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (783,3067,13,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(1369009979335606,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13163043889252866),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-21757574346970227,-10878787173485114),(1369009979335606,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13163043889252866),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(1369009979335606,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13163043889252866),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(1369009979335606,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13163043889252866),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,5305678314021330),(-21757574346970227,-10878787173485114),(1369009979335606,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13163043889252866),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(1369009979335606,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13163043889252866),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(1369009979335606,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13163043889252866),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRL : EfficientHigh.check ruleR04RLRL boxR04RLRL = true := by decide +kernel

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRL boxR04RLRL).symm.trans geometryR04RLRL) hit

def boxR04RLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(1369009979335606,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13163043889252866),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLRR : FullHigh.Rule := .corner [⟨⟨61173275498455552,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨3030980666422528,[4, 12, 9, 2, 6, 10, 1]⟩,.terminal⟩,⟨⟨7853337873049856,[8, 12, 9, 2, 6, 10, 1]⟩,.terminal⟩] .done

theorem geometryR04RLRR : EfficientHigh.check ruleR04RLRR boxR04RLRR = true := by decide +kernel

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRR boxR04RLRR).symm.trans geometryR04RLRR) hit

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 3 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(11790396253380733,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(1369009979335606,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,13163043889252866),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (783,3067,14,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-15922748860273852,-10878787173485114),(4578997090892081,8492022045014946),(-5439393586742557,-355306628713797),(8610882487532388,10465842395876318),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 7, 8, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (783,3067,15,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(3481123985250509,8610882487532388),(-5439393586742557,0),(8610882487532388,14650659227223021),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-21757574346970227,-10878787173485114),(3481123985250509,8610882487532388),(-5439393586742557,0),(8610882487532388,14650659227223021),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(3481123985250509,8610882487532388),(-5439393586742557,0),(8610882487532388,14650659227223021),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(3481123985250509,8610882487532388),(-5439393586742557,0),(8610882487532388,14650659227223021),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,5305678314021330),(-21757574346970227,-10878787173485114),(3481123985250509,8610882487532388),(-5439393586742557,0),(8610882487532388,14650659227223021),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit

def boxR06RLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(3481123985250509,8610882487532388),(-5439393586742557,0),(8610882487532388,14650659227223021),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(3481123985250509,8610882487532388),(-5439393586742557,0),(8610882487532388,14650659227223021),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06RLRL : EfficientHigh.check ruleR06RLRL boxR06RLRL = true := by decide +kernel

theorem areaR06RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRL boxR06RLRL).symm.trans geometryR06RLRL) hit

def boxR06RLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(3481123985250509,8610882487532388),(-5439393586742557,0),(8610882487532388,14650659227223021),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RLRR : FullHigh.Rule := .corner [⟨⟨67459682295561472,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4597911742366464,[7, 4, 12, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06RLRR : EfficientHigh.check ruleR06RLRR boxR06RLRR = true := by decide +kernel

theorem areaR06RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRR boxR06RLRR).symm.trans geometryR06RLRR) hit

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLR 3 hit with left | right
  · exact areaR06RLRL p w left
  · exact areaR06RLRR p w right

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(11790396253380733,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(3481123985250509,8610882487532388),(-5439393586742557,0),(8610882487532388,14650659227223021),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (783,3067,17,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,5305678314021330),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit

def boxR07RLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)

theorem geometryR07RLRL : EfficientHigh.check ruleR07RLRL boxR07RLRL = true := by decide +kernel

theorem areaR07RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRL boxR07RLRL).symm.trans geometryR07RLRL) hit

def boxR07RLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RLRRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR07RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRRL : EfficientHigh.check ruleR07RLRRL boxR07RLRRL = true := by decide +kernel

theorem areaR07RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRRL boxR07RLRRL).symm.trans geometryR07RLRRL) hit

def boxR07RLRRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR07RLRRRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07RLRRRLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR07RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRRRLL : EfficientHigh.check ruleR07RLRRRLL boxR07RLRRRLL = true := by decide +kernel

theorem areaR07RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRRRLL boxR07RLRRRLL).symm.trans geometryR07RLRRRLL) hit

def boxR07RLRRRLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR07RLRRRLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR07RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRRRLRL : EfficientHigh.check ruleR07RLRRRLRL boxR07RLRRRLRL = true := by decide +kernel

theorem areaR07RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRRRLRL boxR07RLRRRLRL).symm.trans geometryR07RLRRRLRL) hit

def boxR07RLRRRLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR07RLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07RLRRRLRR : EfficientHigh.check ruleR07RLRRRLRR boxR07RLRRRLRR = true := by decide +kernel

theorem areaR07RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRRRLRR boxR07RLRRRLRR).symm.trans geometryR07RLRRRLRR) hit

theorem areaR07RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLRRRLR 4 hit with left | right
  · exact areaR07RLRRRLRL p w left
  · exact areaR07RLRRRLRR p w right

theorem areaR07RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLRRRL 7 hit with left | right
  · exact areaR07RLRRRLL p w left
  · exact areaR07RLRRRLR p w right

def boxR07RLRRRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRRRR : EfficientHigh.check ruleR07RLRRRR boxR07RLRRRR = true := by decide +kernel

theorem areaR07RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRRRR boxR07RLRRRR).symm.trans geometryR07RLRRRR) hit

theorem areaR07RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLRRR 8 hit with left | right
  · exact areaR07RLRRRL p w left
  · exact areaR07RLRRRR p w right

theorem areaR07RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLRR 7 hit with left | right
  · exact areaR07RLRRL p w left
  · exact areaR07RLRRR p w right

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLR 3 hit with left | right
  · exact areaR07RLRL p w left
  · exact areaR07RLRR p w right

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(11790396253380733,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (783,3067,19,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,5305678314021330),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RLRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR08RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLL : EfficientHigh.check ruleR08RLRLL boxR08RLRLL = true := by decide +kernel

theorem areaR08RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLL boxR08RLRLL).symm.trans geometryR08RLRLL) hit

def boxR08RLRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR08RLRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RLRLRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR08RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLRLL : EfficientHigh.check ruleR08RLRLRLL boxR08RLRLRLL = true := by decide +kernel

theorem areaR08RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLRLL boxR08RLRLRLL).symm.trans geometryR08RLRLRLL) hit

def boxR08RLRLRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR08RLRLRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR08RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLRLRL : EfficientHigh.check ruleR08RLRLRLRL boxR08RLRLRLRL = true := by decide +kernel

theorem areaR08RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLRLRL boxR08RLRLRLRL).symm.trans geometryR08RLRLRLRL) hit

def boxR08RLRLRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR08RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR08RLRLRLRR : EfficientHigh.check ruleR08RLRLRLRR boxR08RLRLRLRR = true := by decide +kernel

theorem areaR08RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLRLRR boxR08RLRLRLRR).symm.trans geometryR08RLRLRLRR) hit

theorem areaR08RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRLRLR 4 hit with left | right
  · exact areaR08RLRLRLRL p w left
  · exact areaR08RLRLRLRR p w right

theorem areaR08RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRLRL 7 hit with left | right
  · exact areaR08RLRLRLL p w left
  · exact areaR08RLRLRLR p w right

def boxR08RLRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLRR : EfficientHigh.check ruleR08RLRLRR boxR08RLRLRR = true := by decide +kernel

theorem areaR08RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLRR boxR08RLRLRR).symm.trans geometryR08RLRLRR) hit

theorem areaR08RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRLR 8 hit with left | right
  · exact areaR08RLRLRL p w left
  · exact areaR08RLRLRR p w right

theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRL 7 hit with left | right
  · exact areaR08RLRLL p w left
  · exact areaR08RLRLR p w right

def boxR08RLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RLRRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR08RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRL : EfficientHigh.check ruleR08RLRRL boxR08RLRRL = true := by decide +kernel

theorem areaR08RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRL boxR08RLRRL).symm.trans geometryR08RLRRL) hit

def boxR08RLRRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR08RLRRRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RLRRRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR08RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRLL : EfficientHigh.check ruleR08RLRRRLL boxR08RLRRRLL = true := by decide +kernel

theorem areaR08RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRLL boxR08RLRRRLL).symm.trans geometryR08RLRRRLL) hit

def boxR08RLRRRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR08RLRRRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR08RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR08RLRRRLRL : EfficientHigh.check ruleR08RLRRRLRL boxR08RLRRRLRL = true := by decide +kernel

theorem areaR08RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRLRL boxR08RLRRRLRL).symm.trans geometryR08RLRRRLRL) hit

def boxR08RLRRRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR08RLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLRRRLRR : EfficientHigh.check ruleR08RLRRRLRR boxR08RLRRRLRR = true := by decide +kernel

theorem areaR08RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRLRR boxR08RLRRRLRR).symm.trans geometryR08RLRRRLRR) hit

theorem areaR08RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRRLR 4 hit with left | right
  · exact areaR08RLRRRLRL p w left
  · exact areaR08RLRRRLRR p w right

theorem areaR08RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRRL 7 hit with left | right
  · exact areaR08RLRRRLL p w left
  · exact areaR08RLRRRLR p w right

def boxR08RLRRRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRR : EfficientHigh.check ruleR08RLRRRR boxR08RLRRRR = true := by decide +kernel

theorem areaR08RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRR boxR08RLRRRR).symm.trans geometryR08RLRRRR) hit

theorem areaR08RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRR 8 hit with left | right
  · exact areaR08RLRRRL p w left
  · exact areaR08RLRRRR p w right

theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRR 7 hit with left | right
  · exact areaR08RLRRL p w left
  · exact areaR08RLRRR p w right

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 3 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(11790396253380733,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (783,3067,21,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13516374698738143),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13516374698738143),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13516374698738143),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09RL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13516374698738143),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨66802192679606784,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨5255401358321152,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(11790396253380733,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13516374698738143),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (783,3067,22,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10RL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10RLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit

def boxR10RLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10RLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR10RLRL : EfficientHigh.check ruleR10RLRL boxR10RLRL = true := by decide +kernel

theorem areaR10RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRL boxR10RLRL).symm.trans geometryR10RLRL) hit

def boxR10RLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10RLRRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR10RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRRL : EfficientHigh.check ruleR10RLRRL boxR10RLRRL = true := by decide +kernel

theorem areaR10RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRL boxR10RLRRL).symm.trans geometryR10RLRRL) hit

def boxR10RLRRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR10RLRRRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10RLRRRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR10RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRRRLL : EfficientHigh.check ruleR10RLRRRLL boxR10RLRRRLL = true := by decide +kernel

theorem areaR10RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRLL boxR10RLRRRLL).symm.trans geometryR10RLRRRLL) hit

def boxR10RLRRRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR10RLRRRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR10RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRRRLRL : EfficientHigh.check ruleR10RLRRRLRL boxR10RLRRRLRL = true := by decide +kernel

theorem areaR10RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRLRL boxR10RLRRRLRL).symm.trans geometryR10RLRRRLRL) hit

def boxR10RLRRRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR10RLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10RLRRRLRR : EfficientHigh.check ruleR10RLRRRLRR boxR10RLRRRLRR = true := by decide +kernel

theorem areaR10RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRLRR boxR10RLRRRLRR).symm.trans geometryR10RLRRRLRR) hit

theorem areaR10RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRRRLR 6 hit with left | right
  · exact areaR10RLRRRLRL p w left
  · exact areaR10RLRRRLRR p w right

theorem areaR10RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRRRL 7 hit with left | right
  · exact areaR10RLRRRLL p w left
  · exact areaR10RLRRRLR p w right

def boxR10RLRRRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR10RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRRRR : EfficientHigh.check ruleR10RLRRRR boxR10RLRRRR = true := by decide +kernel

theorem areaR10RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRR boxR10RLRRRR).symm.trans geometryR10RLRRRR) hit

theorem areaR10RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRRR 8 hit with left | right
  · exact areaR10RLRRRL p w left
  · exact areaR10RLRRRR p w right

theorem areaR10RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRR 7 hit with left | right
  · exact areaR10RLRRL p w left
  · exact areaR10RLRRR p w right

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLR 5 hit with left | right
  · exact areaR10RLRL p w left
  · exact areaR10RLRR p w right

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(11790396253380733,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (783,3067,23,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RLRLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR11RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRLL : EfficientHigh.check ruleR11RLRLL boxR11RLRLL = true := by decide +kernel

theorem areaR11RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLL boxR11RLRLL).symm.trans geometryR11RLRLL) hit

def boxR11RLRLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR11RLRLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11RLRLRLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR11RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRLRLL : EfficientHigh.check ruleR11RLRLRLL boxR11RLRLRLL = true := by decide +kernel

theorem areaR11RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRLL boxR11RLRLRLL).symm.trans geometryR11RLRLRLL) hit

def boxR11RLRLRLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR11RLRLRLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR11RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRLRLRL : EfficientHigh.check ruleR11RLRLRLRL boxR11RLRLRLRL = true := by decide +kernel

theorem areaR11RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRLRL boxR11RLRLRLRL).symm.trans geometryR11RLRLRLRL) hit

def boxR11RLRLRLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR11RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 8]⟩,.terminal⟩] (.branch (0,1) (.branch (2,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)) .done)

theorem geometryR11RLRLRLRR : EfficientHigh.check ruleR11RLRLRLRR boxR11RLRLRLRR = true := by decide +kernel

theorem areaR11RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRLRR boxR11RLRLRLRR).symm.trans geometryR11RLRLRLRR) hit

theorem areaR11RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLRLR 6 hit with left | right
  · exact areaR11RLRLRLRL p w left
  · exact areaR11RLRLRLRR p w right

theorem areaR11RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLRL 7 hit with left | right
  · exact areaR11RLRLRLL p w left
  · exact areaR11RLRLRLR p w right

def boxR11RLRLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRLRR : EfficientHigh.check ruleR11RLRLRR boxR11RLRLRR = true := by decide +kernel

theorem areaR11RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLRR boxR11RLRLRR).symm.trans geometryR11RLRLRR) hit

theorem areaR11RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLR 8 hit with left | right
  · exact areaR11RLRLRL p w left
  · exact areaR11RLRLRR p w right

theorem areaR11RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRL 7 hit with left | right
  · exact areaR11RLRLL p w left
  · exact areaR11RLRLR p w right

def boxR11RLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RLRRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR11RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRRL : EfficientHigh.check ruleR11RLRRL boxR11RLRRL = true := by decide +kernel

theorem areaR11RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRRL boxR11RLRRL).symm.trans geometryR11RLRRL) hit

def boxR11RLRRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR11RLRRRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11RLRRRLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR11RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRRRLL : EfficientHigh.check ruleR11RLRRRLL boxR11RLRRRLL = true := by decide +kernel

theorem areaR11RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRRRLL boxR11RLRRRLL).symm.trans geometryR11RLRRRLL) hit

def boxR11RLRRRLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR11RLRRRLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR11RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)

theorem geometryR11RLRRRLRL : EfficientHigh.check ruleR11RLRRRLRL boxR11RLRRRLRL = true := by decide +kernel

theorem areaR11RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRRRLRL boxR11RLRRRLRL).symm.trans geometryR11RLRRRLRL) hit

def boxR11RLRRRLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR11RLRRRLRR : FullHigh.Rule := .corner [⟨⟨69935129855514368,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1835823567783424,[9, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨286640614630144,[9, 10, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR11RLRRRLRR : EfficientHigh.check ruleR11RLRRRLRR boxR11RLRRRLRR = true := by decide +kernel

theorem areaR11RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRRRLRR boxR11RLRRRLRR).symm.trans geometryR11RLRRRLRR) hit

theorem areaR11RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRRRLR 6 hit with left | right
  · exact areaR11RLRRRLRL p w left
  · exact areaR11RLRRRLRR p w right

theorem areaR11RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRRRL 7 hit with left | right
  · exact areaR11RLRRRLL p w left
  · exact areaR11RLRRRLR p w right

def boxR11RLRRRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRRRR : EfficientHigh.check ruleR11RLRRRR boxR11RLRRRR = true := by decide +kernel

theorem areaR11RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRRRR boxR11RLRRRR).symm.trans geometryR11RLRRRR) hit

theorem areaR11RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRRR 8 hit with left | right
  · exact areaR11RLRRRL p w left
  · exact areaR11RLRRRR p w right

theorem areaR11RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRR 7 hit with left | right
  · exact areaR11RLRRL p w left
  · exact areaR11RLRRR p w right

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLR 5 hit with left | right
  · exact areaR11RLRL p w left
  · exact areaR11RLRR p w right

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(11790396253380733,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14433541770051400),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (783,3067,24,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-21259117381364741,-10878787173485114),(8610882487532388,17011670971584033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,14130707481316021),(-21259117381364741,-10878787173485114),(8610882487532388,17011670971584033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-21259117381364741,-10878787173485114),(8610882487532388,17011670971584033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-21259117381364741,-10878787173485114),(8610882487532388,17011670971584033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(3537118876014220,5305678314021330),(-5439393586742557,0),(8610882487532388,14130707481316021),(-21259117381364741,-10878787173485114),(8610882487532388,17011670971584033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit

def boxR12RLR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-21259117381364741,-10878787173485114),(8610882487532388,17011670971584033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLRL : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-21259117381364741,-16068952277424928),(8610882487532388,17011670971584033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRL : EfficientHigh.check ruleR12RLRL boxR12RLRL = true := by decide +kernel

theorem areaR12RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRL boxR12RLRL).symm.trans geometryR12RLRL) hit

def boxR12RLRR : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-16068952277424928,-10878787173485114),(8610882487532388,17011670971584033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLRRL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-16068952277424928,-10878787173485114),(8610882487532388,17011670971584033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLRRLL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-16068952277424928,-10878787173485114),(8610882487532388,17011670971584033),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR12RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRLL : EfficientHigh.check ruleR12RLRRLL boxR12RLRRLL = true := by decide +kernel

theorem areaR12RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLL boxR12RLRRLL).symm.trans geometryR12RLRRLL) hit

def boxR12RLRRLR : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-16068952277424928,-10878787173485114),(8610882487532388,17011670971584033),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR12RLRRLRL : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-16068952277424928,-10878787173485114),(8610882487532388,17011670971584033),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRLRL : EfficientHigh.check ruleR12RLRRLRL boxR12RLRRLRL = true := by decide +kernel

theorem areaR12RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLRL boxR12RLRRLRL).symm.trans geometryR12RLRRLRL) hit

def boxR12RLRRLRR : Box := [(9432317002704587,10611356628042660),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-16068952277424928,-10878787173485114),(8610882487532388,17011670971584033),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRLRR : EfficientHigh.check ruleR12RLRRLRR boxR12RLRRLRR = true := by decide +kernel

theorem areaR12RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLRR boxR12RLRRLRR).symm.trans geometryR12RLRRLRR) hit

theorem areaR12RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRLR 8 hit with left | right
  · exact areaR12RLRRLRL p w left
  · exact areaR12RLRRLRR p w right

theorem areaR12RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRL 7 hit with left | right
  · exact areaR12RLRRLL p w left
  · exact areaR12RLRRLR p w right

def boxR12RLRRR : Box := [(10611356628042660,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-16068952277424928,-10878787173485114),(8610882487532388,17011670971584033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRR : EfficientHigh.check ruleR12RLRRR boxR12RLRRR = true := by decide +kernel

theorem areaR12RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRR boxR12RLRRR).symm.trans geometryR12RLRRR) hit

theorem areaR12RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRR 0 hit with left | right
  · exact areaR12RLRRL p w left
  · exact areaR12RLRRR p w right

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLR 5 hit with left | right
  · exact areaR12RLRL p w left
  · exact areaR12RLRR p w right

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(11790396253380733,14148475504056880),(424454265121706416,438602740625763297),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,14130707481316021),(-21259117381364741,-10878787173485114),(8610882487532388,17011670971584033),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (783,3067,25,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit

def boxR13RLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR13RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLL : EfficientHigh.check ruleR13RLRLL boxR13RLRLL = true := by decide +kernel

theorem areaR13RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLL boxR13RLRLL).symm.trans geometryR13RLRLL) hit

def boxR13RLRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR13RLRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13RLRLRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR13RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLRLL : EfficientHigh.check ruleR13RLRLRLL boxR13RLRLRLL = true := by decide +kernel

theorem areaR13RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLRLL boxR13RLRLRLL).symm.trans geometryR13RLRLRLL) hit

def boxR13RLRLRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR13RLRLRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR13RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13RLRLRLRL : EfficientHigh.check ruleR13RLRLRLRL boxR13RLRLRLRL = true := by decide +kernel

theorem areaR13RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLRLRL boxR13RLRLRLRL).symm.trans geometryR13RLRLRLRL) hit

def boxR13RLRLRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR13RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR13RLRLRLRR : EfficientHigh.check ruleR13RLRLRLRR boxR13RLRLRLRR = true := by decide +kernel

theorem areaR13RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLRLRR boxR13RLRLRLRR).symm.trans geometryR13RLRLRLRR) hit

theorem areaR13RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLRLR 6 hit with left | right
  · exact areaR13RLRLRLRL p w left
  · exact areaR13RLRLRLRR p w right

theorem areaR13RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLRL 7 hit with left | right
  · exact areaR13RLRLRLL p w left
  · exact areaR13RLRLRLR p w right

def boxR13RLRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLRR : EfficientHigh.check ruleR13RLRLRR boxR13RLRLRR = true := by decide +kernel

theorem areaR13RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLRR boxR13RLRLRR).symm.trans geometryR13RLRLRR) hit

theorem areaR13RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLR 8 hit with left | right
  · exact areaR13RLRLRL p w left
  · exact areaR13RLRLRR p w right

theorem areaR13RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRL 7 hit with left | right
  · exact areaR13RLRLL p w left
  · exact areaR13RLRLR p w right

def boxR13RLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR13RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRL : EfficientHigh.check ruleR13RLRRL boxR13RLRRL = true := by decide +kernel

theorem areaR13RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRL boxR13RLRRL).symm.trans geometryR13RLRRL) hit

def boxR13RLRRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR13RLRRRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13RLRRRLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR13RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRRLL : EfficientHigh.check ruleR13RLRRRLL boxR13RLRRRLL = true := by decide +kernel

theorem areaR13RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRRLL boxR13RLRRRLL).symm.trans geometryR13RLRRRLL) hit

def boxR13RLRRRLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR13RLRRRLRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR13RLRRRLRLL : Box := [(9432317002704587,10611356628042660),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR13RLRRRLRLLL : Box := [(9432317002704587,10611356628042660),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR13RLRRRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR13RLRRRLRLLL : EfficientHigh.check ruleR13RLRRRLRLLL boxR13RLRRRLRLLL = true := by decide +kernel

theorem areaR13RLRRRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRRLRLLL boxR13RLRRRLRLLL).symm.trans geometryR13RLRRRLRLLL) hit

def boxR13RLRRRLRLLR : Box := [(9432317002704587,10611356628042660),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR13RLRRRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRRLRLLR : EfficientHigh.check ruleR13RLRRRLRLLR boxR13RLRRRLRLLR = true := by decide +kernel

theorem areaR13RLRRRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRRLRLLR boxR13RLRRRLRLLR).symm.trans geometryR13RLRRRLRLLR) hit

theorem areaR13RLRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRRLRLL 8 hit with left | right
  · exact areaR13RLRRRLRLLL p w left
  · exact areaR13RLRRRLRLLR p w right

def boxR13RLRRRLRLR : Box := [(10611356628042660,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR13RLRRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRRLRLR : EfficientHigh.check ruleR13RLRRRLRLR boxR13RLRRRLRLR = true := by decide +kernel

theorem areaR13RLRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRRLRLR boxR13RLRRRLRLR).symm.trans geometryR13RLRRRLRLR) hit

theorem areaR13RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRRLRL 0 hit with left | right
  · exact areaR13RLRRRLRLL p w left
  · exact areaR13RLRRRLRLR p w right

def boxR13RLRRRLRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR13RLRRRLRRL : Box := [(9432317002704587,10611356628042660),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR13RLRRRLRRLL : Box := [(9432317002704587,10611356628042660),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR13RLRRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR13RLRRRLRRLL : EfficientHigh.check ruleR13RLRRRLRRLL boxR13RLRRRLRRLL = true := by decide +kernel

theorem areaR13RLRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRRLRRLL boxR13RLRRRLRRLL).symm.trans geometryR13RLRRRLRRLL) hit

def boxR13RLRRRLRRLR : Box := [(9432317002704587,10611356628042660),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR13RLRRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRRLRRLR : EfficientHigh.check ruleR13RLRRRLRRLR boxR13RLRRRLRRLR = true := by decide +kernel

theorem areaR13RLRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRRLRRLR boxR13RLRRRLRRLR).symm.trans geometryR13RLRRRLRRLR) hit

theorem areaR13RLRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRRLRRL 8 hit with left | right
  · exact areaR13RLRRRLRRLL p w left
  · exact areaR13RLRRRLRRLR p w right

def boxR13RLRRRLRRR : Box := [(10611356628042660,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR13RLRRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRRLRRR : EfficientHigh.check ruleR13RLRRRLRRR boxR13RLRRRLRRR = true := by decide +kernel

theorem areaR13RLRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRRLRRR boxR13RLRRRLRRR).symm.trans geometryR13RLRRRLRRR) hit

theorem areaR13RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRRLRR 0 hit with left | right
  · exact areaR13RLRRRLRRL p w left
  · exact areaR13RLRRRLRRR p w right

theorem areaR13RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRRLR 6 hit with left | right
  · exact areaR13RLRRRLRL p w left
  · exact areaR13RLRRRLRR p w right

theorem areaR13RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRRL 7 hit with left | right
  · exact areaR13RLRRRLL p w left
  · exact areaR13RLRRRLR p w right

def boxR13RLRRRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRRR : EfficientHigh.check ruleR13RLRRRR boxR13RLRRRR = true := by decide +kernel

theorem areaR13RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRRR boxR13RLRRRR).symm.trans geometryR13RLRRRR) hit

theorem areaR13RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRR 8 hit with left | right
  · exact areaR13RLRRRL p w left
  · exact areaR13RLRRRR p w right

theorem areaR13RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRR 7 hit with left | right
  · exact areaR13RLRRL p w left
  · exact areaR13RLRRR p w right

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLR 5 hit with left | right
  · exact areaR13RLRL p w left
  · exact areaR13RLRR p w right

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(11790396253380733,14148475504056880),(438602740625763297,452751216129820178),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,16277110093353873),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (783,3067,26,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,13708226601712246),(-20438660248161669,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (783,3067,27,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,6307255969911302),(-10878787173485114,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨39454302182860544,[4, 12, 9, 2, 6, 1]⟩,.terminal⟩,⟨⟨32603291855067392,[8, 12, 9, 2, 6, 1]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (783,3067,28,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0783B005
