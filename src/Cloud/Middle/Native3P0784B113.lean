import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B113
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨5053245448411648,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14741364181865984,[6, 2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8504448491541760,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18421779401878016,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25336756514230528,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR00RLL : native3View.lookup (784,12082,4,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12082,4,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨5053245448411648,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14741364181865984,[6, 2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8504448491541760,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18421779401878016,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25336756514230528,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done))))))

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,12082,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨5053245448411648,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14741364181865984,[6, 2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8504448491541760,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18421779401878016,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25336756514230528,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RLL : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (784,12082,5,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12082,5,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨5053245448411648,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14741364181865984,[6, 2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8504448491541760,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18421779401878016,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25336756514230528,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (784,12082,6,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12082,6,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨5053245448411648,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14741364181865984,[6, 2, 7, 10, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8504448491541760,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18421779401878016,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25336756514230528,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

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

theorem source_R01 : hybridView.lookup (784,12082,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,12083,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,12083,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR04RLL : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩] (.branch (2,0) (.branch (0,3) (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done) .done) .done)

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,73100456770960552),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (784,12083,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR05LLL : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (784,12085,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12085,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (784,12085,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12085,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,3) .done .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,12085,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR06LLL : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06LLL : native3View.lookup (784,12085,2,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12085,2,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR06RLL : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (784,12085,3,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12085,3,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,12085,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨22797922401454336,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19349096633465856,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15051893473910016,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14858681529097728,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨22797922401454336,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19349096633465856,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15051893473910016,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14858681529097728,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (784,12086,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12086,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨22797922401454336,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19349096633465856,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15051893473910016,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14858681529097728,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,12086,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (784,12087,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (784,12087,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,12087,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (784,12087,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (784,12087,3,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,3,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (784,12087,4,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,4,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (784,12087,5,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,5,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (784,12087,6,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,6,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (784,12087,7,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,7,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,12087,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LLL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR10LLL : native3View.lookup (784,12087,8,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,8,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LRL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR10LRL : native3View.lookup (784,12087,9,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,9,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (2,0) (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done .done)) .done) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RLL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (784,12087,10,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,10,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (784,12087,11,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,11,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (784,12087,12,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,12,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (2,0) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done)

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,12087,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,12087,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (784,12087,13,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,13,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (784,12087,14,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,14,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (784,12087,15,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,15,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (784,12087,16,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,16,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (784,12087,17,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,17,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,12087,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LLL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR13LLL : native3View.lookup (784,12087,18,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,18,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LRL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (784,12087,19,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,19,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (784,12087,20,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,20,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,12087,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR14LLL : native3View.lookup (784,12087,21,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,21,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR14LRL : native3View.lookup (784,12087,22,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,22,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (0,1) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (784,12087,23,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12087,23,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (784,12087,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨16845432784679680,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10999150541152256,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7951782351599872,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21720175471324672,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5638040372741376,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8903012516430080,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (784,12088,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,12088,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨16845432784679680,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10999150541152256,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7951782351599872,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21720175471324672,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5638040372741376,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8903012516430080,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,0) .done (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)) .done)

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,12088,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B113
