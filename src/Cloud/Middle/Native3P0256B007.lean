import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0256B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 1]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RLL : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 5, 1]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR00RLR : native3View.lookup (256,4671,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4671,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00RRL : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 8, 5, 1]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR00RRR : native3View.lookup (256,4671,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4671,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (256,4671,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01LRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR01LRL : native3View.lookup (256,4671,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4671,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR01LRR : native3View.lookup (256,4671,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4671,3,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RLL : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (256,4671,4,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4671,4,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RRL : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (256,4671,5,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4671,5,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (256,4671,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 2, 8, 10, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02RLL : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨42645846366116608,[4, 8, 1, 6]⟩,.terminal⟩,⟨⟨1167721187636224,[4, 2, 10, 1]⟩,.terminal⟩,⟨⟨6732300711062784,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨21511725773112320,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR02RLR : native3View.lookup (256,4673,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4673,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(58951981266903670,61310060517579817),(159170349420639905,162707468296654125),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨42645846366116608,[4, 8, 1, 6]⟩,.terminal⟩,⟨⟨1167721187636224,[4, 2, 10, 1]⟩,.terminal⟩,⟨⟨6732300711062784,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨21511725773112320,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (256,4673,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03LLL : Box := [(58951981266903670,61310060517579817),(148558992792597245,152096111668611465),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨8157524113861120,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨5077824206289152,[4, 8, 1, 6]⟩,.terminal⟩,⟨⟨4757528080769280,[4, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨4836500966244608,[4, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨23060280140296960,[4, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨9852888302744576,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨8157524113861120,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨8157524113861120,[4, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(58951981266903670,61310060517579817),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR03LLR : native3View.lookup (256,4675,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4675,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨8157524113861120,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨5077824206289152,[4, 8, 1, 6]⟩,.terminal⟩,⟨⟨4757528080769280,[4, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨4836500966244608,[4, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨23060280140296960,[4, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨9852888302744576,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨8157524113861120,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨8157524113861120,[4, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (256,4675,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 5, 1, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-20397725950284588),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RLL : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-20397725950284588),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR04RLL : native3View.lookup (256,4677,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4677,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-20397725950284588),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-20397725950284588,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RRL : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-20397725950284588,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (256,4677,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4677,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-20397725950284588,-19037877553598949),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (256,4677,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4677,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (256,4677,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RL : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RLL : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR05RLL : native3View.lookup (256,4677,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4677,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR05RLR : native3View.lookup (256,4677,4,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4677,4,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RRL : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (256,4677,5,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4677,5,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (256,4677,6,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4677,6,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (256,4677,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (256,4677,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 5, 1, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR07RRL : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (256,4684,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4684,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (256,4684,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR08LRL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR08LRL : native3View.lookup (256,4684,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4684,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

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

def boxR08R : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR08RRL : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR08RRL : native3View.lookup (256,4684,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4684,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (256,4684,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 10, 1, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR09LRL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (256,4684,4,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4684,4,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 1, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (256,4684,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR10LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR10LLL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 8, 5, 1, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR10LLR : native3View.lookup (256,4684,6,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4684,6,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 8, 5, 1, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 8, 1, 12]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (256,4684,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 5, 1, 11, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 2, 5, 1, 11, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR11RRL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR11RRR : native3View.lookup (256,4724,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4724,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (256,4724,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12LRL : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR12LRL : native3View.lookup (256,4724,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4724,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR12RRL : native3View.lookup (256,4724,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4724,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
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

theorem source_R12 : hybridView.lookup (256,4724,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 5, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13RRL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 5, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (256,4899,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4899,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (256,4899,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR14LRL : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(61310060517579817,63668139768255964),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR14RRL : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (256,4899,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4899,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (256,4899,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (256,4923,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4923,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (256,4923,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4923,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (256,4923,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4923,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 11]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (256,4923,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,4923,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (256,4923,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0256B007
