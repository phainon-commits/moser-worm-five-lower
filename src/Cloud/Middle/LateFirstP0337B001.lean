import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0337B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(212227132560853208,219301370312881648),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(56593902016227524,75458536021636699),(215764251436867428,219301370312881648),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(219301370312881648,226375608064910089),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (337,161,8,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(212227132560853208,219301370312881648),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR01LLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit

def boxR01LLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR01LLRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR01LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done)

theorem geometryR01LLRL : EfficientHigh.check ruleR01LLRL boxR01LLRL = true := by decide +kernel

theorem areaR01LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRL boxR01LLRL).symm.trans geometryR01LLRL) hit

def boxR01LLRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LLRRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LLRRLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LLRRLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01LLRRLL : EfficientHigh.check ruleR01LLRRLL boxR01LLRRLL = true := by decide +kernel

theorem areaR01LLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRLL boxR01LLRRLL).symm.trans geometryR01LLRRLL) hit

def boxR01LLRRLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LLRRLRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LLRRLRL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01LLRRLRL : EfficientHigh.check ruleR01LLRRLRL boxR01LLRRLRL = true := by decide +kernel

theorem areaR01LLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRLRL boxR01LLRRLRL).symm.trans geometryR01LLRRLRL) hit

def boxR01LLRRLRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LLRRLRRL : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LLRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLRRLRRL : EfficientHigh.check ruleR01LLRRLRRL boxR01LLRRLRRL = true := by decide +kernel

theorem areaR01LLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRLRRL boxR01LLRRLRRL).symm.trans geometryR01LLRRLRRL) hit

def boxR01LLRRLRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LLRRLRRRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LLRRLRRRLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LLRRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLRRLRRRLL : EfficientHigh.check ruleR01LLRRLRRRLL boxR01LLRRLRRRLL = true := by decide +kernel

theorem areaR01LLRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRLRRRLL boxR01LLRRLRRRLL).symm.trans geometryR01LLRRLRRRLL) hit

def boxR01LLRRLRRRLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LLRRLRRRLRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LLRRLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR01LLRRLRRRLRL : EfficientHigh.check ruleR01LLRRLRRRLRL boxR01LLRRLRRRLRL = true := by decide +kernel

theorem areaR01LLRRLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRLRRRLRL boxR01LLRRLRRRLRL).symm.trans geometryR01LLRRLRRRLRL) hit

def boxR01LLRRLRRRLRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LLRRLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR01LLRRLRRRLRR : EfficientHigh.check ruleR01LLRRLRRRLRR boxR01LLRRLRRRLRR = true := by decide +kernel

theorem areaR01LLRRLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRLRRRLRR boxR01LLRRLRRRLRR).symm.trans geometryR01LLRRLRRRLRR) hit

theorem areaR01LLRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRRLRRRLR 6 hit with left | right
  · exact areaR01LLRRLRRRLRL p w left
  · exact areaR01LLRRLRRRLRR p w right

theorem areaR01LLRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRRLRRRL 6 hit with left | right
  · exact areaR01LLRRLRRRLL p w left
  · exact areaR01LLRRLRRRLR p w right

def boxR01LLRRLRRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,213995691998860318),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LLRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLRRLRRRR : EfficientHigh.check ruleR01LLRRLRRRR boxR01LLRRLRRRR = true := by decide +kernel

theorem areaR01LLRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRLRRRR boxR01LLRRLRRRR).symm.trans geometryR01LLRRLRRRR) hit

theorem areaR01LLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRRLRRR 6 hit with left | right
  · exact areaR01LLRRLRRRL p w left
  · exact areaR01LLRRLRRRR p w right

theorem areaR01LLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRRLRR 0 hit with left | right
  · exact areaR01LLRRLRRL p w left
  · exact areaR01LLRRLRRR p w right

theorem areaR01LLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRRLR 5 hit with left | right
  · exact areaR01LLRRLRL p w left
  · exact areaR01LLRRLRR p w right

theorem areaR01LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRRL 5 hit with left | right
  · exact areaR01LLRRLL p w left
  · exact areaR01LLRRLR p w right

def boxR01LLRRR : Box := [(56593902016227524,75458536021636699),(213995691998860318,215764251436867428),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LLRRR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01LLRRR : EfficientHigh.check ruleR01LLRRR boxR01LLRRR = true := by decide +kernel

theorem areaR01LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRR boxR01LLRRR).symm.trans geometryR01LLRRR) hit

theorem areaR01LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRR 1 hit with left | right
  · exact areaR01LLRRL p w left
  · exact areaR01LLRRR p w right

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLR 8 hit with left | right
  · exact areaR01LLRL p w left
  · exact areaR01LLRR p w right

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,75458536021636699),(215764251436867428,219301370312881648),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(219301370312881648,226375608064910089),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (337,161,9,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨46291067962004992,[0, 7, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨25766526075922944,[10, 11, 6, 0, 9, 8]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (337,161,10,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(212227132560853208,219301370312881648),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR03LLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit

def boxR03LLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR03LLRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR03LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR03LLRL : EfficientHigh.check ruleR03LLRL boxR03LLRL = true := by decide +kernel

theorem areaR03LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRL boxR03LLRL).symm.trans geometryR03LLRL) hit

def boxR03LLRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03LLRR : FullHigh.Rule := .corner [⟨⟨11510090368841216,[6, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨22277144943035392,[0, 7, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨38270358726051328,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,75458536021636699),(215764251436867428,219301370312881648),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(219301370312881648,226375608064910089),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[0, 7, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (337,161,11,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨2957100872317696,[10, 11, 6, 0, 9, 2]⟩,.terminal⟩,⟨⟨34962088386043392,[0, 7, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨29006995435384832,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨5131409344182016,[0, 2, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (337,161,13,0) = some boxR04 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0337B001
