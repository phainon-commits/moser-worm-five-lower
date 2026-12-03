import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0671B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def boxR00L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 1, 10, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) .done .done)))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (671,328,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,18864634005409174),(307729342213237151,311266461089251372),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR01L : Box := [(0,18864634005409174),(307729342213237151,311266461089251372),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR01LL : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 9, 5, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(9432317002704587,18864634005409174),(307729342213237151,311266461089251372),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨50062733824001280,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨7479124492606208,[0, 1, 4]⟩,.terminal⟩,⟨⟨14515735721320448,[0, 2, 1, 4]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,3) .done .done))

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,18864634005409174),(307729342213237151,311266461089251372),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 1, 9, 5]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (671,348,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR02L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR02LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR02LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR02LLL : native3View.lookup (671,351,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,351,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 5, 4, 6]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

def boxR02LRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR02LRL : native3View.lookup (671,351,1,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,351,1,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 5, 4, 6]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 0 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR02RL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR02RLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR02RLL : native3View.lookup (671,351,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,351,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR02RLR : native3View.lookup (671,351,3,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,351,3,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 0 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

def boxR02RRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR02RRL : native3View.lookup (671,351,4,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,351,4,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR02RRR : native3View.lookup (671,351,5,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,351,5,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 0 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (671,351,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR03L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR03LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR03LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR03LLL : native3View.lookup (671,351,6,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,351,6,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

def boxR03LRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR03LRL : native3View.lookup (671,351,7,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,351,7,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 0 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(16145404664123228,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (671,351,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR04L : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR04LL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR04LLL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

theorem exactR04LLL : native3View.lookup (671,430,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 10, 11]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR04LRL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR04LRR : native3View.lookup (671,430,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR04RL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR04RRL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR04RRR : native3View.lookup (671,430,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (671,430,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR05L : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR05LL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR05LLL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 5, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,3) .done (.branch (2,1) .done (.branch (1,0) (.branch (2,0) (.branch (0,3) .done .done) .done) .done))))

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 10, 11]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR05LRL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10, 11]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done .done))

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR05RL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR05RRL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR05RRR : native3View.lookup (671,430,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (671,430,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR06L : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR06LL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR06LLL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

theorem exactR06LLL : native3View.lookup (671,430,4,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,4,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 1, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR06LRL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR06LRR : native3View.lookup (671,430,5,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,5,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR06RL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR06RRL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR06RRR : native3View.lookup (671,430,6,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,6,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (671,430,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR07L : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR07LL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR07LLL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 10, 11]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR07LRL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR07LRR : native3View.lookup (671,430,7,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,7,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR07RL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR07RRL : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,18864634005409174),(282969510081137611,311266461089251372),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR07RRR : native3View.lookup (671,430,8,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,8,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (671,430,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR08L : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR08LL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR08LLL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (1,1) (.branch (2,0) .done .done) .done))))

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 10, 11]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)))

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR08LRL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

theorem exactR08LRL : native3View.lookup (671,430,9,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,9,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR08LRR : native3View.lookup (671,430,10,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,10,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR08RL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR08RLL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR08RLR : native3View.lookup (671,430,11,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,11,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR08RRL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR08RRR : native3View.lookup (671,430,12,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,12,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (671,430,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR09L : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR09LL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR09LLL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 4]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10, 11]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done .done))

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR09LRL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

theorem exactR09LRL : native3View.lookup (671,430,13,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,13,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 10, 11]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done .done))

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR09RL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR09RLL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR09RLR : native3View.lookup (671,430,14,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,14,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR09RRL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR09RRR : native3View.lookup (671,430,15,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,15,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (671,430,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR10L : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR10LL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR10LLL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

theorem exactR10LLL : native3View.lookup (671,430,16,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,16,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR10LLR : native3View.lookup (671,430,17,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,17,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR10LRL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done))

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR10LRR : native3View.lookup (671,430,18,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,18,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR10RL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR10RLL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR10RLR : native3View.lookup (671,430,19,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,19,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR10RRL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR10RRR : native3View.lookup (671,430,20,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,20,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (671,430,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR11L : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR11LL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR11LLL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR11LLR : native3View.lookup (671,430,21,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,21,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR11LRL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

theorem exactR11LRL : native3View.lookup (671,430,22,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,22,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR11LRR : native3View.lookup (671,430,23,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,23,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR11RL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]

def boxR11RLL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR11RLR : native3View.lookup (671,430,24,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,24,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]

def boxR11RRL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(169781706048682566,198078657056796327),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR11RRR : native3View.lookup (671,430,25,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,430,25,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (671,430,7,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR12L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR12LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR12LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR12LLL : native3View.lookup (671,441,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,441,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR12LLR : native3View.lookup (671,441,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,441,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR12LRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR12LRR : native3View.lookup (671,441,2,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(671,441,2,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 9, 10, 5, 11, 6, 0]⟩,(.cut 2 7 true (.side 9 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (671,441,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR13L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 5, 11, 0]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 9, 10, 11, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (671,441,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR14L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR14LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 4, 5, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777)]

def boxR14RL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 10, 5, 11, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 10, 5, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (671,441,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR15L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR15LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 4, 5, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(198078657056796327,205152894808824767),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (671,441,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0671B001
