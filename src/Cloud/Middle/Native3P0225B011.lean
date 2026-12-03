import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0225B011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 11, 0, 12, 9, 1]⟩,(.cut 3 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def boxR00RLL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

theorem exactR00RLL : native3View.lookup (225,474,10,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,474,10,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def boxR00RRL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

theorem exactR00RRL : native3View.lookup (225,474,11,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,474,11,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 5, 3, 4, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (1,1) .done .done))))) .done)

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (225,474,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR01LLL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0)]

theorem exactR01LLL : native3View.lookup (225,482,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,482,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

theorem exactR01LLR : native3View.lookup (225,482,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,482,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 12, 2, 5, 1, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) .done .done))

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR01RLL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 12, 2, 3, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

theorem exactR01RLR : native3View.lookup (225,482,2,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,482,2,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR01RRL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 12, 2, 3, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

theorem exactR01RRR : native3View.lookup (225,482,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,482,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (225,482,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(90196531338362613,91965090776369723),(198078657056796327,199847216494803437),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(90196531338362613,91965090776369723),(198078657056796327,199847216494803437),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-12916323731298583,-8610882487532389)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 3, 1, 7, 10, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,75458536021636699),(90196531338362613,91965090776369723),(198078657056796327,199847216494803437),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(90196531338362613,91965090776369723),(198078657056796327,199847216494803437),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR02RLL : Box := [(66026219018932111,75458536021636699),(90196531338362613,91965090776369723),(198078657056796327,199847216494803437),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-12916323731298583,-8610882487532389)]

theorem exactR02RLL : native3View.lookup (225,570,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,570,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,75458536021636699),(90196531338362613,91965090776369723),(198078657056796327,199847216494803437),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-12916323731298583,-8610882487532389)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨58748663437482240,[11, 5, 1, 7, 10]⟩,.terminal⟩,⟨⟨6591095805676544,[0, 5, 1, 7, 10]⟩,.terminal⟩,⟨⟨2043530360008192,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨4674304434760960,[0, 2, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,75458536021636699),(90196531338362613,91965090776369723),(198078657056796327,199847216494803437),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR02RRL : Box := [(66026219018932111,75458536021636699),(90196531338362613,91965090776369723),(198078657056796327,199847216494803437),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-12916323731298583,-8610882487532389)]

theorem exactR02RRL : native3View.lookup (225,570,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,570,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(66026219018932111,75458536021636699),(90196531338362613,91965090776369723),(198078657056796327,199847216494803437),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-12916323731298583,-8610882487532389)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨58748663437482240,[11, 5, 1, 7, 10]⟩,.terminal⟩,⟨⟨6591095805676544,[0, 5, 1, 7, 10]⟩,.terminal⟩,⟨⟨2043530360008192,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨4674304434760960,[0, 2, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (225,570,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨50154193025492224,[11, 2, 9, 3, 10]⟩,.terminal⟩,⟨⟨7151434860064000,[0, 2, 9, 3, 1, 4, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13210016493930496,[11, 2, 9, 1, 4, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1541949658441216,[11, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 9, 1, 4, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,1) (.branch (1,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done) .done) .done))))

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 8, 2, 12, 9, 1, 7, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (225,591,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨50154193025492224,[11, 2, 9, 3, 10]⟩,.terminal⟩,⟨⟨7151434860064000,[0, 2, 9, 3, 1, 4, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13210016493930496,[11, 2, 9, 1, 4, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1541949658441216,[11, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR04LRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 9, 1, 4, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(66026219018932111,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨50154193025492224,[11, 2, 9, 3, 10]⟩,.terminal⟩,⟨⟨7151434860064000,[0, 2, 9, 3, 1, 4, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13210016493930496,[11, 2, 9, 1, 4, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1541949658441216,[11, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 0 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR04RL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨50154193025492224,[11, 2, 9, 3, 10]⟩,.terminal⟩,⟨⟨7151434860064000,[0, 2, 9, 3, 1, 4, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13210016493930496,[11, 2, 9, 1, 4, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1541949658441216,[11, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR04RRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

theorem exactR04RRL : native3View.lookup (225,591,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,591,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(66026219018932111,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨50154193025492224,[11, 2, 9, 3, 10]⟩,.terminal⟩,⟨⟨7151434860064000,[0, 2, 9, 3, 1, 4, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13210016493930496,[11, 2, 9, 1, 4, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1541949658441216,[11, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 0 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (225,591,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨50154193025492224,[11, 2, 9, 3, 10]⟩,.terminal⟩,⟨⟨7151434860064000,[0, 2, 9, 3, 1, 4, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13210016493930496,[11, 2, 9, 1, 4, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1541949658441216,[11, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR05LRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(66026219018932111,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨50154193025492224,[11, 2, 9, 3, 10]⟩,.terminal⟩,⟨⟨7151434860064000,[0, 2, 9, 3, 1, 4, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13210016493930496,[11, 2, 9, 1, 4, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1541949658441216,[11, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 0 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨50154193025492224,[11, 2, 9, 3, 10]⟩,.terminal⟩,⟨⟨7151434860064000,[0, 2, 9, 3, 1, 4, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13210016493930496,[11, 2, 9, 1, 4, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1541949658441216,[11, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR05RRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 9, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,0) .done .done) .done)

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(66026219018932111,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨50154193025492224,[11, 2, 9, 3, 10]⟩,.terminal⟩,⟨⟨7151434860064000,[0, 2, 9, 3, 1, 4, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13210016493930496,[11, 2, 9, 1, 4, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1541949658441216,[11, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 0 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (225,591,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def boxR06LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨50154193025492224,[11, 2, 9, 3, 10]⟩,.terminal⟩,⟨⟨7151434860064000,[0, 2, 9, 3, 1, 4, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13210016493930496,[11, 2, 9, 1, 4, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1541949658441216,[11, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,1) (.branch (1,1) .done .done) .done)) .done))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(201615775932810547,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (225,591,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (225,594,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def boxR08LL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨70629767280553984,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨1427826757373952,[0, 11, 2, 9, 3]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(66026219018932111,75458536021636699),(84890853024341283,99039328528398163),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def boxR08LRL : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(66026219018932111,75458536021636699),(91965090776369723,99039328528398163),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

theorem exactR08LRR : native3View.lookup (225,601,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,601,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 5, 9, 3, 1, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (225,601,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def boxR09L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 5, 3, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,1) .done .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 5, 3, 1, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (225,601,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR10LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR10LRL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR10LRL : native3View.lookup (225,674,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,674,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 9, 1, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (0,0) .done (.branch (2,0) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)) .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (225,674,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR11LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 7, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 7, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (225,674,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR12L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR12LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,183930181552739446),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR12LRL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR12LRL : native3View.lookup (225,674,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,674,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 4, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(0,10878787173485113),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (225,674,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR13L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR13LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR13LRL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR13LRL : native3View.lookup (225,674,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,674,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR13LRR : native3View.lookup (225,674,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,674,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR13RL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR13RRL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR13RRL : native3View.lookup (225,674,4,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,674,4,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR13RRR : native3View.lookup (225,674,5,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,674,5,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (225,674,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR14L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR14LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 7, 10, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 3, 7, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (225,674,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR15L : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR15LL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,183930181552739446),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 10, 11, 0, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR15LRL : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

theorem exactR15LRL : native3View.lookup (225,674,6,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,674,6,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(183930181552739446,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)]

theorem exactR15LRR : native3View.lookup (225,674,7,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(225,674,7,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (225,674,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0225B011
