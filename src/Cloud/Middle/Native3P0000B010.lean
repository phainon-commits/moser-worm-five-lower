import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0000B010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR00L : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR00LL : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-21757574346970227,-20397725950284588),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR00LRL : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-13992684042240132),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (0,5944,5,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5944,5,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(62489100142917890,63668139768255964),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 10, 1, 7, 12, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (0,5944,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR01LRL : Box := [(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR01LRL : native3View.lookup (0,5949,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5949,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (0,5949,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5949,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR01RL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR01RRL : Box := [(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (0,5949,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5949,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (0,5949,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5949,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (0,5949,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7, 4]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (0,5949,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR03RLL : Box := [(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (0,5949,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5949,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (0,5949,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3767261088295421,-3229080932824647)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3767261088295421,-3229080932824647)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 10, 1, 7, 12, 4, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3767261088295421,-3229080932824647)]

def boxR04RL : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-17678029156913310),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3767261088295421,-3229080932824647)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 10, 1, 7, 12, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-11839963420357035),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3767261088295421,-3229080932824647)]

def boxR04RRL : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-11839963420357035),(-17678029156913310,-16318180760227671),(-15069044353181680,-13992684042240132),(-5439393586742557,-4079545190056918),(-3767261088295421,-3229080932824647)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 10, 1, 7, 12, 4, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-11839963420357035),(-17678029156913310,-16318180760227671),(-13992684042240132,-12916323731298583),(-5439393586742557,-4079545190056918),(-3767261088295421,-3229080932824647)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 10, 1, 7, 12, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (0,5961,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def boxR05LL : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 5, 6, 10, 1, 4]⟩,(.cut 3 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 5, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def boxR05RL : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (0,5966,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def boxR06L : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def boxR06LL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def boxR06LRL : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

theorem exactR06LRL : native3View.lookup (0,5966,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5966,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(63668139768255964,66026219018932111),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def boxR06RL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (0,5966,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(62489100142917890,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR07LL : Box := [(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-17678029156913310),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR07LRL : Box := [(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-17678029156913310,-16318180760227671),(-15069044353181680,-13992684042240132),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-17678029156913310,-16318180760227671),(-13992684042240132,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 10, 1, 7, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 10, 1, 7, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (0,5972,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(62489100142917890,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR08LL : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-20397725950284588),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 10, 1, 7, 12, 4]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR08LRL : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-13992684042240132),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 10, 1, 12, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 10, 1, 7, 12, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(62489100142917890,63668139768255964),(38908307636156421,42445426512170641),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (0,5972,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63668139768255964),(28296951008113761,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR09RL : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-20397725950284588),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 7, 12, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-13992684042240132),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 5, 2, 1, 7, 12, 4]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (0,5973,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(35371188760142201,42445426512170641),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR10LL : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-20397725950284588),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 7, 12, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR10LRL : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-13992684042240132),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (0,5973,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5973,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(62489100142917890,63668139768255964),(38908307636156421,42445426512170641),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (0,5973,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 6, 10, 1, 12, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 10, 1, 12, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR11RRL : Box := [(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 10, 1, 12, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (0,5977,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5977,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (0,5977,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 10, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR12LRL : Box := [(61310060517579817,63668139768255964),(35371188760142201,38908307636156421),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (0,5977,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5977,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,63668139768255964),(38908307636156421,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 10, 1, 7, 12, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 7, 12, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (0,5977,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13LL : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 6, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 5, 2, 10, 1, 12, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 12, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13RRL : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (0,5983,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5983,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (0,5983,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR14LL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR14LRL : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (0,5983,1,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5983,1,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(63668139768255964,66026219018932111),(38908307636156421,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 12, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 7, 12, 4]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (0,5983,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR15LL : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR15LLL : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR15LLL : native3View.lookup (0,5989,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5989,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR15LLR : native3View.lookup (0,5989,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5989,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR15LRL : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR15LRL : native3View.lookup (0,5989,2,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5989,2,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR15LRR : native3View.lookup (0,5989,3,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5989,3,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR15RLL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR15RLL : native3View.lookup (0,5989,4,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5989,4,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 10, 1, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR15RRL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR15RRL : native3View.lookup (0,5989,5,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,5989,5,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (0,5989,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0000B010
