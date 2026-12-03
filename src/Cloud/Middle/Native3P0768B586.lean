import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B586
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR00LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨18980160268331776,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨1772632803600384,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨10388139493019904,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨40916661472975872,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR00LRR : native3View.lookup (768,30890,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30890,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 0 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR00RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨18980160268331776,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨1772632803600384,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨10388139493019904,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨40916661472975872,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR00RRR : native3View.lookup (768,30890,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30890,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 0 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,30890,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨18980160268331776,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨1772632803600384,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨10388139493019904,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨40916661472975872,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR01LLR : native3View.lookup (768,30890,4,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30890,4,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨18980160268331776,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨1772632803600384,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨10388139493019904,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨40916661472975872,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR01LRR : native3View.lookup (768,30890,5,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30890,5,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 0 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR01RLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨18980160268331776,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨1772632803600384,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨10388139493019904,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨40916661472975872,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR01RLR : native3View.lookup (768,30890,6,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30890,6,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 0 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR01RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨18980160268331776,[6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨1772632803600384,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨10388139493019904,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨40916661472975872,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR01RRR : native3View.lookup (768,30890,7,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30890,7,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 0 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,30890,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (768,30891,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30891,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨41400070236900864,[2, 1, 3, 5, 4, 6]⟩,.terminal⟩,⟨⟨3828018814950144,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨26829504986076928,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR02LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR02LRL : native3View.lookup (768,30891,1,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30891,1,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨41400070236900864,[2, 1, 3, 5, 4, 6]⟩,.terminal⟩,⟨⟨3828018814950144,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨26829504986076928,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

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

def boxR02R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR02RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR02RRL : native3View.lookup (768,30891,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30891,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨41400070236900864,[2, 1, 3, 5, 4, 6]⟩,.terminal⟩,⟨⟨3828018814950144,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨26829504986076928,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,30891,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR03LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR03LRL : native3View.lookup (768,30891,3,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30891,3,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨41400070236900864,[2, 1, 3, 5, 4, 6]⟩,.terminal⟩,⟨⟨3828018814950144,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨26829504986076928,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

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

def boxR03R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 3]⟩,(.rotate 1 .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR03RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR03RRL : native3View.lookup (768,30891,4,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30891,4,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨41400070236900864,[2, 1, 3, 5, 4, 6]⟩,.terminal⟩,⟨⟨3828018814950144,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨26829504986076928,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 0 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,30891,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (768,30891,7,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30891,7,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨41400070236900864,[2, 1, 3, 5, 4, 6]⟩,.terminal⟩,⟨⟨3828018814950144,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨26829504986076928,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR04LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR04LRL : native3View.lookup (768,30891,8,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30891,8,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨41400070236900864,[2, 1, 3, 5, 4, 6]⟩,.terminal⟩,⟨⟨3828018814950144,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨26829504986076928,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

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

def boxR04R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (1,1) (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,1) .done .done)) .done)) .done) .done)

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨41400070236900864,[2, 1, 3, 5, 4, 6]⟩,.terminal⟩,⟨⟨3828018814950144,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨26829504986076928,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 0 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04RRL : native3View.lookup (768,30891,9,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30891,9,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-8072702332061615,-7803612254326228),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨41400070236900864,[2, 1, 3, 5, 4, 6]⟩,.terminal⟩,⟨⟨3828018814950144,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨26829504986076928,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,30891,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR05LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR05RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR05RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR05RRR : native3View.lookup (768,30892,0,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30892,0,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,30892,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,30892,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,30892,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR08RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR08RRL : native3View.lookup (768,30892,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30892,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,30892,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR09LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR09LRL : native3View.lookup (768,30892,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30892,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR09RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR09RRL : native3View.lookup (768,30892,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30892,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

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

theorem source_R09 : hybridView.lookup (768,30892,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR10RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR10RRL : native3View.lookup (768,30892,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30892,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR10RRR : native3View.lookup (768,30892,5,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30892,5,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (768,30892,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR11LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR11LRL : native3View.lookup (768,30892,6,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30892,6,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR11LRR : native3View.lookup (768,30892,7,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30892,7,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR11RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR11RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR11RRL : native3View.lookup (768,30892,8,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30892,8,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR11RRR : native3View.lookup (768,30892,9,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30892,9,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (768,30892,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR12LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR12LRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR12LRL : native3View.lookup (768,30893,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30893,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR12RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR12RRL : native3View.lookup (768,30893,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30893,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (768,30893,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR13LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR13LRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (768,30893,3,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30893,3,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR13RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR13RRL : native3View.lookup (768,30893,4,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30893,4,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (768,30893,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR14LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (768,30893,5,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30893,5,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR14LRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR14LRL : native3View.lookup (768,30893,6,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30893,6,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR14RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR14RRL : native3View.lookup (768,30893,7,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30893,7,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (768,30893,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨36489527446132224,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11765970850659328,[0, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12318703490841344,[2, 1, 3, 5, 4, 0, 6]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11483392250295040,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (768,30897,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30897,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 12, 4, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR15RRL : native3View.lookup (768,30897,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30897,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR15RRR : native3View.lookup (768,30897,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30897,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,30897,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B586
