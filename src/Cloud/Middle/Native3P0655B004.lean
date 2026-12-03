import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0655B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def boxR00L : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def boxR00LL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def boxR00LLL : Box := [(0,9432317002704587),(311266461089251372,325414936593308252),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

theorem exactR00LLR : native3View.lookup (655,3486,2,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3486,2,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def boxR00LRL : Box := [(0,9432317002704587),(311266461089251372,325414936593308252),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

theorem exactR00LRL : native3View.lookup (655,3486,3,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3486,3,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

theorem exactR00LRR : native3View.lookup (655,3486,4,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3486,4,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def boxR00RL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def boxR00RRL : Box := [(0,9432317002704587),(311266461089251372,325414936593308252),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

theorem exactR00RRL : native3View.lookup (655,3486,5,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3486,5,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

theorem exactR00RRR : native3View.lookup (655,3486,6,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3486,6,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (655,3486,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR01L : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 9, 4, 10, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR01RL : Box := [(0,9432317002704587),(311266461089251372,325414936593308252),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR01RLL : Box := [(0,9432317002704587),(311266461089251372,325414936593308252),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨4015845706731264,[3, 1, 9, 4, 11, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17627278015674112,[11, 0, 2, 12, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨50414470315522560,[11, 2, 12, 1, 9, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,9432317002704587),(311266461089251372,325414936593308252),(212227132560853208,219301370312881648),(-5439393586742557,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

theorem exactR01RLR : native3View.lookup (655,3695,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3695,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR01RRL : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨4015845706731264,[3, 1, 9, 4, 11, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17627278015674112,[11, 0, 2, 12, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨50414470315522560,[11, 2, 12, 1, 9, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,9432317002704587),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-5439393586742557,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

theorem exactR01RRR : native3View.lookup (655,3695,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3695,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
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

theorem source_R01 : hybridView.lookup (655,3695,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR02L : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 9, 4, 10, 11]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 8, 4, 5, 10, 11]⟩,(.cut 3 7 true (.side 8 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,0) (.branch (0,0) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (655,3695,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR03LLL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR03LLR : native3View.lookup (655,3783,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR03LRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 2, 12, 1, 3, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR03LRR : native3View.lookup (655,3783,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR03RLL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR03RLR : native3View.lookup (655,3783,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR03RRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR03RRR : native3View.lookup (655,3783,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (655,3783,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 11]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR04LRL : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR04LRR : native3View.lookup (655,3783,4,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,4,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR04RL : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 5, 11]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 2, 1, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (655,3783,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,0),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR05LLL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 1, 3, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR05LLR : native3View.lookup (655,3783,5,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,5,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR05LRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 1, 3, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR05LRR : native3View.lookup (655,3783,6,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,6,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-10878787173485114,0),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 1, 3, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (655,3783,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,0),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR06LL : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR06LLL : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR06LLR : native3View.lookup (655,3783,7,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,7,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR06LRL : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR06LRR : native3View.lookup (655,3783,8,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,8,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-10878787173485114,0),(17221764975064777,34443529950129554),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 1, 3, 4]⟩,(.cut 3 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,0) .done .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (655,3783,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR07LL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR07LLL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR07LLL : native3View.lookup (655,3783,9,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,9,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR07LLR : native3View.lookup (655,3783,10,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,10,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR07LRL : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR07LRR : native3View.lookup (655,3783,11,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,11,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,75458536021636699),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 3, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (655,3783,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR08LL : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR08LLL : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR08LLL : native3View.lookup (655,3783,12,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,12,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR08LLR : native3View.lookup (655,3783,13,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,13,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR08LRL : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (1,0) .done .done))) .done)

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR08LRR : native3View.lookup (655,3783,14,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3783,14,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 7 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,75458536021636699),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 3, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (655,3783,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def boxR09LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def boxR09LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

theorem exactR09LLL : native3View.lookup (655,3835,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def boxR09LRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

theorem exactR09LRL : native3View.lookup (655,3835,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

theorem exactR09LRR : native3View.lookup (655,3835,2,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,2,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 8, 5, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def boxR09RRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 8, 5, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (655,3835,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def boxR10LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def boxR10LRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

theorem exactR10LRL : native3View.lookup (655,3835,3,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,3,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 10]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (0,0) .done (.branch (0,1) .done .done))))) .done)

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def boxR10RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def boxR10RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

theorem exactR10RLL : native3View.lookup (655,3835,4,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,4,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

theorem exactR10RLR : native3View.lookup (655,3835,5,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,5,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def boxR10RRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

theorem exactR10RRL : native3View.lookup (655,3835,6,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,6,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

theorem exactR10RRR : native3View.lookup (655,3835,7,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,7,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (655,3835,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR11LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR11LLL : native3View.lookup (655,3835,8,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,8,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR11LLR : native3View.lookup (655,3835,9,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,9,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR11LRR : native3View.lookup (655,3835,10,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,10,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR11RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR11RLL : native3View.lookup (655,3835,11,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,11,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR11RLR : native3View.lookup (655,3835,12,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,12,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def boxR11RRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR11RRL : native3View.lookup (655,3835,13,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,13,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR11RRR : native3View.lookup (655,3835,14,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,14,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (655,3835,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR12LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def boxR12LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def boxR12LRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 7, 1, 10]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR12RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def boxR12RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

theorem exactR12RLL : native3View.lookup (655,3835,15,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,15,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

theorem exactR12RLR : native3View.lookup (655,3835,16,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3835,16,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def boxR12RRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 7, 1, 9, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 9, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (655,3835,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,4305441243766194),(-21757574346970227,0),(0,17221764975064777)]

def boxR13L : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,4305441243766194),(-21757574346970227,0),(0,17221764975064777)]

def boxR13LL : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,0),(0,17221764975064777)]

def boxR13LLL : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR13LLL : native3View.lookup (655,3862,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3862,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR13LLR : native3View.lookup (655,3862,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3862,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,4305441243766194),(-21757574346970227,0),(0,17221764975064777)]

def boxR13LRL : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,4305441243766194),(-10878787173485114,0),(0,17221764975064777)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(198078657056796327,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,4305441243766194),(-21757574346970227,0),(0,17221764975064777)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨33617858805362176,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12638963549089280,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨25800771683476480,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (655,3862,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(169781706048682566,198078657056796327),(-21757574346970227,-19037877553598949),(0,17221764975064777),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,17221764975064777)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(169781706048682566,198078657056796327),(-21757574346970227,-19037877553598949),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,17221764975064777)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(169781706048682566,198078657056796327),(-21757574346970227,-19037877553598949),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,17221764975064777)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (655,3880,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(169781706048682566,198078657056796327),(-21757574346970227,-19037877553598949),(0,17221764975064777),(-10878787173485114,0),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(169781706048682566,198078657056796327),(-21757574346970227,-19037877553598949),(0,8610882487532388),(-10878787173485114,0),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 8, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(169781706048682566,198078657056796327),(-21757574346970227,-19037877553598949),(8610882487532388,17221764975064777),(-10878787173485114,0),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 3, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (655,3880,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0655B004
