import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0000B047
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13454503886769358,-12916323731298583),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13454503886769358,-12916323731298583),(-17678029156913310,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨49054984769425152,[5, 2, 6, 1, 7, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23002609268502784,[7, 0, 4, 5, 2, 6, 1]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,68384298269608258),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13454503886769358,-12916323731298583),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(66026219018932111,68384298269608258),(28296951008113761,31834069884127981),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13454503886769358,-12916323731298583),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨49054984769425152,[5, 2, 6, 1, 7, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23002609268502784,[7, 0, 4, 5, 2, 6, 1]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(66026219018932111,68384298269608258),(31834069884127981,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13454503886769358,-12916323731298583),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(66026219018932111,68384298269608258),(31834069884127981,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-13454503886769358,-12916323731298583),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR00RRL : native3View.lookup (0,11466,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11466,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(66026219018932111,68384298269608258),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-13454503886769358,-12916323731298583),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (0,11466,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11466,3,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (0,11466,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 0]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LRL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR01LRL : native3View.lookup (0,11469,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11469,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 10, 1, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (0,11469,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR02LL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 0]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR02LRL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (0,11469,1,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11469,1,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02RL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 0]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02RRL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (0,11469,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11469,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (0,11469,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03LL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03LLL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03RLL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (0,11469,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04LL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR04LLL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (0,11469,3,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11469,3,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04LRL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (0,11469,4,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11469,4,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04RL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR04RLL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (0,11469,5,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11469,5,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 5, 6, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RRL : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (0,11469,6,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11469,6,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 1, 11, 12, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (0,11469,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16145404664123229,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16145404664123229,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-16318180760227671,-14958332363542032),(-16145404664123229,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(70742377520284405,75458536021636699),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-16145404664123229,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (0,11581,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11581,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-16318180760227671,-14958332363542032),(-16145404664123229,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,75458536021636699),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-14958332363542032,-13598483966856393),(-16145404664123229,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 11]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16145404664123229,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-14958332363542032),(-16145404664123229,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(70742377520284405,75458536021636699),(31834069884127981,35371188760142201),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-14958332363542032,-13598483966856393),(-16145404664123229,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 11]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (0,11581,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR06LL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR06LLL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR06LLL : native3View.lookup (0,11614,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11614,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR06LLR : native3View.lookup (0,11614,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11614,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨17056502115737856,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨55001091922190080,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06RLL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR06RLL : native3View.lookup (0,11614,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11614,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR06RLR : native3View.lookup (0,11614,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11614,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨17056502115737856,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨55001091922190080,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (0,11614,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07LL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR07LLL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR07LLL : native3View.lookup (0,11614,4,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11614,4,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨17056502115737856,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨55001091922190080,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07LRL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR07LRL : native3View.lookup (0,11614,5,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11614,5,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨17056502115737856,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨55001091922190080,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR07RLL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR07RLL : native3View.lookup (0,11614,6,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11614,6,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨17056502115737856,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨55001091922190080,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07RRL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR07RRL : native3View.lookup (0,11614,7,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11614,7,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨17056502115737856,[9, 2, 10, 1, 11, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨55001091922190080,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (0,11614,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (0,11616,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11616,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (0,11616,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11616,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 0 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 6, 1, 11, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 11]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (0,11616,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (0,11616,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11616,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 0 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (0,11616,3,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11616,3,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 0 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09RRL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (0,11616,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11616,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 0 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (0,11616,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 10, 1, 11, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 6, 1, 11, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (0,11616,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (0,11616,5,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11616,5,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (0,11616,6,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11616,6,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 0 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (0,11616,7,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11616,7,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-21077650148627408),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 0 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (0,11616,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (0,11617,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11617,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 2, 1, 11]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (0,11617,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11617,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 2, 1, 11, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 2, 1, 11, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (0,11617,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (0,11617,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11617,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (0,11617,3,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11617,3,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (0,11617,4,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11617,4,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (0,11617,5,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11617,5,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (0,11617,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 2, 10, 1, 11, 0]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,0) (.branch (2,3) (.branch (1,1) .done (.branch (0,1) .done (.branch (0,3) (.branch (2,1) .done .done) .done))) .done) .done))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 2, 10, 1, 11, 7, 0]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 2, 1, 11, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (0,11617,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (0,11617,6,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11617,6,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (0,11617,7,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11617,7,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (0,11617,8,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11617,8,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(10611356628042660,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (0,11617,9,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11617,9,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,70742377520284405),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (0,11617,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0000B047
