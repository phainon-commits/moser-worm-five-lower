import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0731B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-43515148693940453,-21757574346970227),(-34443529950129554,0),(0,21757574346970226),(0,8610882487532388)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-43515148693940453,-21757574346970227),(-34443529950129554,-17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 9, 10]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,75458536021636699),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-43515148693940453,-21757574346970227),(-17221764975064777,0),(0,21757574346970226),(0,8610882487532388)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-43515148693940453,-21757574346970227),(-17221764975064777,0),(0,21757574346970226),(0,8610882487532388)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 3, 10]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-43515148693940453,-21757574346970227),(-17221764975064777,0),(0,21757574346970226),(0,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 9, 3, 10, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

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

theorem source_R00 : hybridView.lookup (731,142,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,0),(-34443529950129554,0),(0,21757574346970226),(0,8610882487532388)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,0),(-34443529950129554,-17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 9, 3, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,75458536021636699),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,0),(-17221764975064777,0),(0,21757574346970226),(0,8610882487532388)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,0),(-17221764975064777,0),(0,21757574346970226),(0,8610882487532388)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 3, 10, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,0),(-17221764975064777,0),(0,21757574346970226),(0,8610882487532388)]

def boxR01RRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(0,21757574346970226),(0,8610882487532388)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 3, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(-17221764975064777,0),(0,21757574346970226),(0,8610882487532388)]

theorem exactR01RRR : native3View.lookup (731,142,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(731,142,0,0),boxR01RRR,exactR01RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (731,142,1,0) = some boxR01 := by native_decide
end FifthStrict.CloudMiddle.Native3P0731B000
