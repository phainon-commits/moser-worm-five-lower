import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0256B041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 11, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done (.branch (2,1) (.branch (1,1) .done .done) .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (256,10589,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01LRL : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR01LRL : native3View.lookup (256,10589,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,10589,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR01LRR : native3View.lookup (256,10589,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,10589,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done)) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (256,10589,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 11, 12, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩] (.branch (1,0) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (256,10589,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03LLL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR03LLL : native3View.lookup (256,10589,2,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,10589,2,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR03LLR : native3View.lookup (256,10589,3,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,10589,3,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03LRL : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (256,10589,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,10589,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (256,10589,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,10589,5,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (256,10589,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04LLL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR04LLL : native3View.lookup (256,10589,6,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,10589,6,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 12, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04LRL : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (256,10589,7,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,10589,7,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 12, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (256,10589,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05RRL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (256,11200,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11200,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (256,11200,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11200,1,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (256,11200,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06LRL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR06LRL : native3View.lookup (256,11200,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11200,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (256,11200,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11200,3,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (256,11200,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (256,11200,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (256,11200,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (256,11200,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨7318531054385408,[8, 10, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨7592175262260480,[8, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨19217594133865472,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨37929293587416576,[0, 8, 5, 1, 6]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (256,11354,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨37089249860168448,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17759796785152256,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17208547392607232,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨37089249860168448,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17759796785152256,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17208547392607232,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 2, 10, 1, 11, 6, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (256,11399,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11399,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (256,11399,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨37089249860168448,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17759796785152256,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17208547392607232,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (256,11399,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11399,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨37089249860168448,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17759796785152256,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17208547392607232,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (256,11399,2,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11399,2,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨37089249860168448,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17759796785152256,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17208547392607232,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨37089249860168448,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17759796785152256,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17208547392607232,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (256,11399,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11399,3,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (256,11399,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨37089249860168448,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17759796785152256,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17208547392607232,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 2, 10, 1, 11, 6, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (256,11399,4,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11399,4,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (256,11399,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨37089249860168448,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17759796785152256,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17208547392607232,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (256,11399,5,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11399,5,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨37089249860168448,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17759796785152256,[10, 1, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17208547392607232,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (256,11399,6,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11399,6,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (256,11399,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 5, 1]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,3) .done .done))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR15RLL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR15RLR : native3View.lookup (256,11453,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,11453,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR15RRL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 8, 5, 1]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (256,11453,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0256B041
