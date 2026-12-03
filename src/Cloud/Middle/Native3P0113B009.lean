import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨33823539935176704,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨8189625862112256,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨15251545047258368,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9132128750952448,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨5660754442428160,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(5439393586742556,6799241983428195),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨33823539935176704,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨8189625862112256,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨15251545047258368,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9132128750952448,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨5660754442428160,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(6799241983428195,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,6799241983428195),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨33823539935176704,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨8189625862112256,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨15251545047258368,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9132128750952448,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨5660754442428160,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(6799241983428195,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (113,259,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,259,0,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (113,259,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨33823539935176704,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨8189625862112256,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨15251545047258368,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9132128750952448,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨5660754442428160,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,259,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨33823539935176704,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨8189625862112256,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨15251545047258368,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9132128750952448,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨5660754442428160,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(5439393586742556,6799241983428195),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨33823539935176704,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨8189625862112256,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨15251545047258368,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9132128750952448,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨5660754442428160,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(6799241983428195,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,6799241983428195),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨33823539935176704,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨8189625862112256,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨15251545047258368,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9132128750952448,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨5660754442428160,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(6799241983428195,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (113,259,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,259,1,0),boxR02RRR,exactR02RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,259,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨33823539935176704,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨8189625862112256,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨15251545047258368,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9132128750952448,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨5660754442428160,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,259,6,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,263,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,263,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨24019198012642816,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨24019198012642560,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨24019198012642560,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨24019198012642816,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨24019198012642560,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨24019198012642560,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,263,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨24019198012642816,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨24019198012642560,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨24019198012642560,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,73100456770960552),(84006573305337727,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨24019198012642816,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨24019198012642560,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨24019198012642560,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,263,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,71921417145622478),(83122293586334172,84006573305337727),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(70742377520284405,71921417145622478),(83122293586334172,84006573305337727),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,71921417145622478),(83122293586334172,84006573305337727),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨38447006970356224,[0, 2, 1, 11, 7]⟩,.terminal⟩,⟨⟨5154900222470912,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨20121389272441088,[0, 9, 2, 11, 7]⟩,.terminal⟩,⟨⟨8334297572659712,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,265,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def boxR09LL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,3537118876014220),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (113,268,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,268,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09RL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,3537118876014220),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (113,268,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,268,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,268,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def boxR10LL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done)) .done))

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,3537118876014220),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (113,268,2,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,268,2,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,268,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def boxR11LL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done))

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,3537118876014220),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (1,0) .done .done))) .done)

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,268,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12RL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,268,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,268,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RL : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(71921417145622478,73100456770960552),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(8159090380113834,10878787173485113),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,268,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(71921417145622478,73100456770960552),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(71921417145622478,73100456770960552),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(71921417145622478,73100456770960552),(84006573305337727,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(71921417145622478,73100456770960552),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨13496304866585856,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨10266877916149760,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨17032640265071872,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨12119734253827584,[0, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨12103118259746304,[0, 8, 2, 1, 7]⟩,.terminal⟩,⟨⟨7038918476546560,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(71921417145622478,73100456770960552),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-10225422953944712,-9687242798473938),(5439393586742556,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,271,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B009
