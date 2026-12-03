import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9872677252123021),(-1359848396685640,0),(-2152720621883098,-1289538379447116)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,26496,18,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9589874253954246),(-1359848396685640,0),(-2152720621883098,-1051632306395552)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (768,26497,19,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2799145695117646)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,26501,10,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(350174768725407793,350616908584909570),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03LLL : Box := [(73100456770960552,75458536021636699),(350174768725407793,350616908584909570),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8879972565267777),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03LLLL : Box := [(73100456770960552,75458536021636699),(350174768725407793,350616908584909570),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8879972565267777),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR03LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 10, 1, 3, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LLLL : EfficientHigh.check ruleR03LLLL boxR03LLLL = true := by decide +kernel

theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLL boxR03LLLL).symm.trans geometryR03LLLL) hit

def boxR03LLLR : Box := [(73100456770960552,75458536021636699),(350174768725407793,350616908584909570),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8879972565267777),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR03LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LLLR : EfficientHigh.check ruleR03LLLR boxR03LLLR = true := by decide +kernel

theorem areaR03LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLR boxR03LLLR).symm.trans geometryR03LLLR) hit

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLL 8 hit with left | right
  · exact areaR03LLLL p w left
  · exact areaR03LLLR p w right

def boxR03LLR : Box := [(73100456770960552,75458536021636699),(350174768725407793,350616908584909570),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8879972565267777,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03LLRL : Box := [(73100456770960552,75458536021636699),(350174768725407793,350616908584909570),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8879972565267777,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR03LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LLRL : EfficientHigh.check ruleR03LLRL boxR03LLRL = true := by decide +kernel

theorem areaR03LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRL boxR03LLRL).symm.trans geometryR03LLRL) hit

def boxR03LLRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,350616908584909570),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8879972565267777,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR03LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR03LLRR : EfficientHigh.check ruleR03LLRR boxR03LLRR = true := by decide +kernel

theorem areaR03LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRR boxR03LLRR).symm.trans geometryR03LLRR) hit

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLR 8 hit with left | right
  · exact areaR03LLRL p w left
  · exact areaR03LLRR p w right

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(73100456770960552,75458536021636699),(350616908584909570,351059048444411348),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03LRL : Box := [(73100456770960552,75458536021636699),(350616908584909570,351059048444411348),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8879972565267777),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03LRLL : Box := [(73100456770960552,75458536021636699),(350616908584909570,351059048444411348),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8879972565267777),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR03LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRLL : EfficientHigh.check ruleR03LRLL boxR03LRLL = true := by decide +kernel

theorem areaR03LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLL boxR03LRLL).symm.trans geometryR03LRLL) hit

def boxR03LRLR : Box := [(73100456770960552,75458536021636699),(350616908584909570,351059048444411348),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8879972565267777),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR03LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LRLR : EfficientHigh.check ruleR03LRLR boxR03LRLR = true := by decide +kernel

theorem areaR03LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLR boxR03LRLR).symm.trans geometryR03LRLR) hit

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRL 8 hit with left | right
  · exact areaR03LRLL p w left
  · exact areaR03LRLR p w right

def boxR03LRR : Box := [(73100456770960552,75458536021636699),(350616908584909570,351059048444411348),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8879972565267777,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03LRRL : Box := [(73100456770960552,75458536021636699),(350616908584909570,351059048444411348),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8879972565267777,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR03LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRRL : EfficientHigh.check ruleR03LRRL boxR03LRRL = true := by decide +kernel

theorem areaR03LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRL boxR03LRRL).symm.trans geometryR03LRRL) hit

def boxR03LRRR : Box := [(73100456770960552,75458536021636699),(350616908584909570,351059048444411348),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8879972565267777,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR03LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR03LRRR : EfficientHigh.check ruleR03LRRR boxR03LRRR = true := by decide +kernel

theorem areaR03LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRR boxR03LRRR).symm.trans geometryR03LRRR) hit

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRR 8 hit with left | right
  · exact areaR03LRRL p w left
  · exact areaR03LRRR p w right

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(351059048444411348,351943328163414903),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03RL : Box := [(73100456770960552,75458536021636699),(351059048444411348,351501188303913125),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03RLL : Box := [(73100456770960552,75458536021636699),(351059048444411348,351501188303913125),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8879972565267777),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03RLLL : Box := [(73100456770960552,75458536021636699),(351059048444411348,351501188303913125),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8879972565267777),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR03RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLLL : EfficientHigh.check ruleR03RLLL boxR03RLLL = true := by decide +kernel

theorem areaR03RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLL boxR03RLLL).symm.trans geometryR03RLLL) hit

def boxR03RLLR : Box := [(73100456770960552,75458536021636699),(351059048444411348,351501188303913125),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8879972565267777),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR03RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RLLR : EfficientHigh.check ruleR03RLLR boxR03RLLR = true := by decide +kernel

theorem areaR03RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLR boxR03RLLR).symm.trans geometryR03RLLR) hit

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLL 8 hit with left | right
  · exact areaR03RLLL p w left
  · exact areaR03RLLR p w right

def boxR03RLR : Box := [(73100456770960552,75458536021636699),(351059048444411348,351501188303913125),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8879972565267777,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨24116990295788800,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨358505422231296,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨22927988699984896,[2, 1, 3, 8, 4, 6]⟩,.terminal⟩,⟨⟨24654109619922944,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73100456770960552,75458536021636699),(351501188303913125,351943328163414903),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9149062643003164,-8610882487532389),(-17848010206499015,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨24116990295788800,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨358505422231296,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨22927988699984896,[2, 1, 3, 8, 4, 6]⟩,.terminal⟩,⟨⟨24654109619922944,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (768,26510,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04L : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-13185413809033971),(-16998104958570491,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨57174219543090432,[0, 4, 6, 2, 1]⟩,.terminal⟩,⟨⟨13912233581740032,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨846067598799360,[0, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨125073314298112,[4, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13185413809033971,-12916323731298583),(-16998104958570491,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04RL : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13185413809033971,-12916323731298583),(-16998104958570491,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04RLL : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13185413809033971,-12916323731298583),(-16998104958570491,-16658142859399081),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨57174219543090432,[0, 4, 6, 2, 1]⟩,.terminal⟩,⟨⟨13912233581740032,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨846067598799360,[0, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨125073314298112,[4, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(66026219018932111,67205258644270184),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13185413809033971,-12916323731298583),(-16658142859399081,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 8, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(67205258644270184,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13185413809033971,-12916323731298583),(-16998104958570491,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨57174219543090432,[0, 4, 6, 2, 1]⟩,.terminal⟩,⟨⟨13912233581740032,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨846067598799360,[0, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨125073314298112,[4, 6, 2, 1, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (768,26532,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨46155135807367168,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨2303326347923200,[6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨23599131882637568,[4, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,26543,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,68384298269608258),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR06L : Box := [(66026219018932111,68384298269608258),(345753370130390018,346195509989891795),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨59603893774253568,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨5182699534578176,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7271000729096192,[2, 1, 5, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(66026219018932111,68384298269608258),(346195509989891795,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(66026219018932111,68384298269608258),(346195509989891795,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8879972565267777),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨59603893774253568,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨5182699534578176,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7271000729096192,[2, 1, 5, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(66026219018932111,68384298269608258),(346195509989891795,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8879972565267777,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR06RRL : Box := [(66026219018932111,68384298269608258),(346195509989891795,346416579919642684),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8879972565267777,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨59603893774253568,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨5182699534578176,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7271000729096192,[2, 1, 5, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(66026219018932111,68384298269608258),(346416579919642684,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-8879972565267777,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR06RRRL : Box := [(66026219018932111,68384298269608258),(346416579919642684,346637649849393573),(7074237752028440,8842797190035550),(-19037877553598949,-18357953355256130),(-8879972565267777,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(66026219018932111,68384298269608258),(346416579919642684,346637649849393573),(8842797190035550,10611356628042660),(-19037877553598949,-18357953355256130),(-8879972565267777,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨9913313431408128,[11, 4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨49197227296203520,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨12947053310316288,[2, 1, 5, 4, 0, 6]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 2 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (768,26552,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,69563337894946331),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8839998254687264),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨57870233674533632,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨12899959794146048,[6, 2, 1, 8, 5, 4, 0, 9]⟩,.terminal⟩,⟨⟨1287400569248256,[6, 2, 10, 1, 8, 4, 0, 9]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,26559,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,69563337894946331),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8699599076735944),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,26559,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,69563337894946331),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8973407846016905),(-5439393586742557,-4079545190056918),(-4305441243766195,-3451164599377360)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,26559,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,69563337894946331),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8860687431087434),(-4079545190056918,-2719696793371279),(-2152720621883098,-1390630139850746)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,26559,7,0) = some boxR10 := by native_decide

def boxR11 : Box := [(69563337894946331,70742377520284405),(346416579919642684,346637649849393573),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-8879972565267777,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-9028320776705389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,26560,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-17678029156913310,-16318180760227671),(-12877460909106107,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2345116559692185)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,26570,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-19037877553598949,-17323340241924401),(-11358737587213838,-10763603109415486),(-17678029156913310,-16318180760227671),(-12241315572237009,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,-1207860376029184)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨49244957823010560,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18319551989444352,[6, 2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨2570400392188416,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨1922683833284608,[2, 1, 8, 4, 0, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,3) (.branch (1,1) .done .done) .done))

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,26605,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-390875698282799)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨4103993435776512,[11, 4, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4252356376120064,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨20183272780053504,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨43517971445977856,[2, 1, 11, 4, 9, 6]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,26754,10,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-19207858603184654,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-19207858603184654,-19122868078391802),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨52091376330723328,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨14756664661059584,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨5209553046145024,[6, 2, 7, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(73100456770960552,75458536021636699),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-19122868078391802,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-19122868078391802,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def boxR15RLL : Box := [(73100456770960552,75458536021636699),(347521929568397128,347742999498148016),(5305678314021330,7074237752028440),(-19122868078391802,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def boxR15RLLL : Box := [(73100456770960552,75458536021636699),(347521929568397128,347742999498148016),(5305678314021330,7074237752028440),(-19122868078391802,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16998104958570491),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR15RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (0,1) .done .done) .done)))

theorem geometryR15RLLL : EfficientHigh.check ruleR15RLLL boxR15RLLL = true := by decide +kernel

theorem areaR15RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLL boxR15RLLL).symm.trans geometryR15RLLL) hit

def boxR15RLLR : Box := [(73100456770960552,75458536021636699),(347521929568397128,347742999498148016),(5305678314021330,7074237752028440),(-19122868078391802,-19037877553598949),(-9687242798473938,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR15RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLLR : EfficientHigh.check ruleR15RLLR boxR15RLLR = true := by decide +kernel

theorem areaR15RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLR boxR15RLLR).symm.trans geometryR15RLLR) hit

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLL 5 hit with left | right
  · exact areaR15RLLL p w left
  · exact areaR15RLLR p w right

def boxR15RLR : Box := [(73100456770960552,75458536021636699),(347742999498148016,347964069427898905),(5305678314021330,7074237752028440),(-19122868078391802,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨45638400471489792,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨8075355144897536,[6, 2, 7, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨3793237538749440,[9, 6, 2, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨14550600882791168,[9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(73100456770960552,75458536021636699),(347521929568397128,347964069427898905),(5305678314021330,7074237752028440),(-19122868078391802,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨52091376330723328,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨14756664661059584,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨5209553046145024,[6, 2, 7, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (768,26757,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B019
