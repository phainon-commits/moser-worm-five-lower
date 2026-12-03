import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0751B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(169781706048682566,198078657056796327),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-5439393586742557,0),(0,17221764975064777)]

def boxR00L : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(169781706048682566,198078657056796327),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,17221764975064777)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,18864634005409174),(254672559073023850,268821034577080730),(169781706048682566,198078657056796327),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,17221764975064777)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 10, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 6 true (.side 11 true) (.cut 0 2 true (.side 11 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (751,91,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(2719696793371278,5439393586742556),(0,4305441243766194),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR01L : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(2719696793371278,5439393586742556),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(2719696793371278,5439393586742556),(0,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (751,175,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR02L : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (751,178,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR03L : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (751,178,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR04L : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 9, 1, 5, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (751,181,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR05L : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(5439393586742556,8159090380113834),(0,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (751,181,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR06L : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (751,185,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (751,190,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR08L : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (751,190,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR09L : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(8159090380113834,10878787173485113),(0,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (751,190,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 3, 1, 4, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,14148475504056880),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (751,192,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 5, 4, 10]⟩,(.cut 2 4 true (.side 7 true) .terminal (.cut 3 6 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,14148475504056880),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (751,192,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) (.branch (2,3) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done) .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,14148475504056880),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (751,192,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 4, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,14148475504056880),(311266461089251372,339563412097365133),(198078657056796327,226375608064910089),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (751,192,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(0,21757574346970226),(8610882487532388,12916323731298582),(0,21757574346970226),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def boxR14L : Box := [(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(0,10878787173485113),(8610882487532388,12916323731298582),(0,21757574346970226),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def boxR14LL : Box := [(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(0,10878787173485113),(8610882487532388,12916323731298582),(0,10878787173485113),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def boxR14LLL : Box := [(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(0,10878787173485113),(8610882487532388,12916323731298582),(0,10878787173485113),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(0,10878787173485113),(8610882487532388,12916323731298582),(0,10878787173485113),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 1, 8, 4, 10]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(0,10878787173485113),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 1, 8, 4, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(0,21757574346970226),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def boxR14RL : Box := [(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(0,10878787173485113),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def boxR14RLL : Box := [(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(0,10878787173485113),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR14RLL : native3View.lookup (751,252,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(751,252,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(0,10878787173485113),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,18864634005409174),(325414936593308252,332489174345336692),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (751,252,0,0) = some boxR14 := by native_decide
end FifthStrict.CloudMiddle.Native3P0751B000
