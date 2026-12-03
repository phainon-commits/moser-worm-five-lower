import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B081
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (113,1973,6,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1973,6,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,1973,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,1973,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (113,1990,2,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1990,2,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02LLR : native3View.lookup (113,1990,3,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1990,3,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨46136689285078272,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨25920904752849664,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,1990,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR03LLL : native3View.lookup (113,1990,4,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1990,4,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR03LLR : native3View.lookup (113,1990,5,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1990,5,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,12918559768513571),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨46136689285078272,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨25920904752849664,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,1990,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-9687242798473938),(10878787173485113,11558711371827932),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-17221764975064777,-16145404664123229),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-16145404664123229,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (113,1994,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1994,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-17221764975064777,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-9687242798473938),(10878787173485113,11558711371827932),(-17221764975064777,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-17221764975064777,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-17221764975064777,-16145404664123229),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-16145404664123229,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (113,1994,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1994,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,1994,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-9687242798473938),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-13992684042240132),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (113,1994,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1994,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-9687242798473938),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-13992684042240132),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (113,1994,3,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1994,3,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (113,1994,4,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1994,4,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,1994,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,1994,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (113,1997,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1997,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-17221764975064777,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (113,1997,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1997,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,1997,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (113,1997,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1997,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (113,1997,3,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1997,3,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,1997,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR09LLL : native3View.lookup (113,1997,4,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1997,4,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR09LLR : native3View.lookup (113,1997,5,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1997,5,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(12918559768513571,13598483966856391),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,1997,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (113,2001,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2001,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-17221764975064777,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (113,2001,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2001,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨29087268770246400,[1, 4, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨42970325267681536,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,2001,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done .done) .done)

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (113,2001,2,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2001,2,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨29087268770246400,[1, 4, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨42970325267681536,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,2001,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done .done) .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(13258521867684981,13598483966856391),(-10763603109415486,-8610882487532389),(12238635570170752,12918559768513571),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨29087268770246400,[1, 4, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨42970325267681536,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,2001,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨34698871371835136,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31233845839848960,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6124876826243840,[5, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-17221764975064777,-16145404664123229),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-16145404664123229,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (113,2010,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2010,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-17221764975064777,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-17221764975064777,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨34698871371835136,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31233845839848960,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6124876826243840,[5, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-17221764975064777,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-17221764975064777,-16145404664123229),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨34698871371835136,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31233845839848960,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6124876826243840,[5, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done .done))) .done)

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-16145404664123229,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (113,2010,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2010,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,2010,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(12238635570170752,13598483966856391),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨34698871371835136,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31233845839848960,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6124876826243840,[5, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-17221764975064777,-16145404664123229),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨34698871371835136,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31233845839848960,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6124876826243840,[5, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done .done))) .done)

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-16145404664123229,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (113,2010,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2010,2,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-17221764975064777,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨34698871371835136,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31233845839848960,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6124876826243840,[5, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) (.branch (0,0) .done (.branch (0,3) .done .done)) .done))

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,2010,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨34698871371835136,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31233845839848960,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6124876826243840,[5, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-13992684042240132),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (113,2010,3,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2010,3,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-13992684042240132,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (113,2010,4,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2010,4,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨34698871371835136,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31233845839848960,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6124876826243840,[5, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-13992684042240132),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (113,2010,5,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2010,5,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-13992684042240132,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (113,2010,6,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2010,6,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,2010,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B081
