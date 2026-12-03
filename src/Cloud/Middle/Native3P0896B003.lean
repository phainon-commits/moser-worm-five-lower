import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0896B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨29292088231147264,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨42765505806780672,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR00LRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR00LRL : native3View.lookup (896,1250,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1250,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨29292088231147264,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨42765505806780672,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(222838489188895868,226375608064910089),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨29292088231147264,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨42765505806780672,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (896,1250,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR01LL : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01LLL : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR01RL : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RLL : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (896,1253,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR02LL : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR02LLL : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR02RL : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR02RLL : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(222838489188895868,226375608064910089),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (896,1256,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR03LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (1,0) .done (.branch (1,1) .done (.branch (0,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)))) .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (896,1361,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098)]

def boxR04LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 8, 5, 10]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098)]

def boxR04RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (896,1374,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 1, 8, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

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

theorem source_R05 : hybridView.lookup (896,1380,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

theorem exactR06LLR : native3View.lookup (896,1432,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(896,1432,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨38499564760749056,[11, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨8242564391617792,[2, 1, 3, 4, 10, 11]⟩,.terminal⟩,⟨⟨25315464885561088,[11, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (896,1432,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 5, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨38499564760749056,[11, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨8242564391617792,[2, 1, 3, 4, 10, 11]⟩,.terminal⟩,⟨⟨25315464885561088,[11, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨38499564760749056,[11, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨8242564391617792,[2, 1, 3, 4, 10, 11]⟩,.terminal⟩,⟨⟨25315464885561088,[11, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (896,1432,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR08LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (896,1566,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(222838489188895868,224607048626902978),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 1, 5, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(222838489188895868,224607048626902978),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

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

theorem source_R09 : hybridView.lookup (896,1575,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR10LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 8, 5, 10]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR10RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR10RLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(222838489188895868,224607048626902978),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 1, 3, 5, 4, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(222838489188895868,224607048626902978),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (896,1577,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11RLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 1, 5, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-12238635570170754,-11558711371827934),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 8, 5, 4, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (896,1579,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR12LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 12, 1, 8, 5, 4, 10, 0]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 8, 5, 4, 10, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR12RLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 12, 1, 3, 5, 4, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 12, 1, 8, 4, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 8, 5, 4, 10, 0]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (896,1581,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR13LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨49055858567105024,[12, 1, 3, 4, 10, 0, 11, 2]⟩,.terminal⟩,⟨⟨5822212948311808,[0, 2, 7, 12, 1, 4]⟩,.terminal⟩,⟨⟨6509941248698624,[12, 1, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨3440550982678784,[5, 0, 6, 2, 12, 1]⟩,(.rotate 4 .terminal)⟩,⟨⟨7229030291133696,[11, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,3) (.branch (0,0) .done (.branch (2,0) .done (.branch (1,1) .done .done))) .done)) .done))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (896,1582,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR14RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 4]⟩,.terminal⟩] .done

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

theorem source_R14 : hybridView.lookup (896,1629,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(224607048626902978,226375608064910089),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (896,1629,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0896B003
