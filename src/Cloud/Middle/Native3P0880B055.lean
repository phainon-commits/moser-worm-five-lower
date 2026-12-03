import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B055
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨26919418199966464,[5, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17285695265791744,[7, 1, 11, 8, 4, 5, 0, 9, 6, 2]⟩,(.cut 3 9 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨9991620681220096,[7, 1, 11, 8, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6339890238072320,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6578639222776064,[7, 1, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1787379551773696,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3154950878327552,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (880,9809,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9809,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨26919418199966464,[5, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17285695265791744,[7, 1, 11, 8, 4, 5, 0, 9, 6, 2]⟩,(.cut 3 9 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨9991620681220096,[7, 1, 11, 8, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6339890238072320,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6578639222776064,[7, 1, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1787379551773696,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3154950878327552,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨26919418199966464,[5, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17285695265791744,[7, 1, 11, 8, 4, 5, 0, 9, 6, 2]⟩,(.cut 3 9 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨9991620681220096,[7, 1, 11, 8, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6339890238072320,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6578639222776064,[7, 1, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1787379551773696,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3154950878327552,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,9809,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-7265432098855454),(4079545190056917,5439393586742556),(-8879972565267777,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-7265432098855454),(4079545190056917,5439393586742556),(-8879972565267777,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-7265432098855454),(4079545190056917,5439393586742556),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR01RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-7265432098855454),(4079545190056917,5439393586742556),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR01RLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-7265432098855454),(4079545190056917,5439393586742556),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨55904653528388864,[6, 2, 7, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14229820325399808,[6, 2, 7, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨1591959195357952,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨331160988781312,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-7265432098855454),(4079545190056917,5439393586742556),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-7265432098855454),(4079545190056917,5439393586742556),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨55904653528388864,[6, 2, 7, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14229820325399808,[6, 2, 7, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨1591959195357952,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨331160988781312,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,9848,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR02LLL : native3View.lookup (880,9876,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9876,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR02LLR : native3View.lookup (880,9876,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9876,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨28125741876527104,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8862019797572864,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨17370560492743168,[2, 1, 3, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17699271871084800,[6, 2, 1, 8, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR02RLL : native3View.lookup (880,9876,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9876,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR02RLR : native3View.lookup (880,9876,3,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9876,3,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨28125741876527104,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8862019797572864,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨17370560492743168,[2, 1, 3, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17699271871084800,[6, 2, 1, 8, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (880,9876,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR03RLL : native3View.lookup (880,9876,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9876,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done))) .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨28125741876527104,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8862019797572864,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨17370560492743168,[2, 1, 3, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17699271871084800,[6, 2, 1, 8, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (880,9876,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (880,9877,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9877,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (880,9877,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9877,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 4 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,9877,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (880,9877,2,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9877,2,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,3) (.branch (1,1) (.branch (0,3) (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done) .done) .done) .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,9877,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06LLL : native3View.lookup (880,9877,3,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9877,3,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (880,9877,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,3) (.branch (1,1) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,9877,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨4541541653127936,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18114658813226752,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1675331888024576,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29828598664947456,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14646992926962944,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3250470091638272,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,9877,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨24462546952336640,[2, 1, 3, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14855405562043648,[6, 2, 7, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2484084248491776,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8036494448186368,[2, 1, 3, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8940370074535168,[1, 11, 5, 12, 0, 6, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13278692752334336,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,0) (.branch (2,1) (.branch (1,0) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)) .done) .done)

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨24462546952336640,[2, 1, 3, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14855405562043648,[6, 2, 7, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2484084248491776,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8036494448186368,[2, 1, 3, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8940370074535168,[1, 11, 5, 12, 0, 6, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13278692752334336,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (880,9880,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9880,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RLR : native3View.lookup (880,9880,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9880,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨24462546952336640,[2, 1, 3, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14855405562043648,[6, 2, 7, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2484084248491776,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8036494448186368,[2, 1, 3, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8940370074535168,[1, 11, 5, 12, 0, 6, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13278692752334336,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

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

theorem source_R09 : hybridView.lookup (880,9880,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (880,9880,2,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9880,2,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR10LLR : native3View.lookup (880,9880,3,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9880,3,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨24462546952336640,[2, 1, 3, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14855405562043648,[6, 2, 7, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2484084248491776,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8036494448186368,[2, 1, 3, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8940370074535168,[1, 11, 5, 12, 0, 6, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13278692752334336,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨24462546952336640,[2, 1, 3, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14855405562043648,[6, 2, 7, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2484084248491776,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8036494448186368,[2, 1, 3, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8940370074535168,[1, 11, 5, 12, 0, 6, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13278692752334336,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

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

theorem source_R10 : hybridView.lookup (880,9880,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨24149201848301824,[8, 5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11398802907314688,[6, 2, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19522882073018368,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,.terminal⟩,⟨⟨9284152092490496,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7702555116802560,[6, 2, 7, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨24149201848301824,[8, 5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11398802907314688,[6, 2, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19522882073018368,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,.terminal⟩,⟨⟨9284152092490496,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7702555116802560,[6, 2, 7, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (880,9885,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9885,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨24149201848301824,[8, 5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11398802907314688,[6, 2, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19522882073018368,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,.terminal⟩,⟨⟨9284152092490496,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7702555116802560,[6, 2, 7, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,9885,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨24149201848301824,[8, 5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11398802907314688,[6, 2, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19522882073018368,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,.terminal⟩,⟨⟨9284152092490496,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7702555116802560,[6, 2, 7, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨24149201848301824,[8, 5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11398802907314688,[6, 2, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19522882073018368,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,.terminal⟩,⟨⟨9284152092490496,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7702555116802560,[6, 2, 7, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (880,9885,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9885,1,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨24149201848301824,[8, 5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11398802907314688,[6, 2, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19522882073018368,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,.terminal⟩,⟨⟨9284152092490496,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7702555116802560,[6, 2, 7, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,9885,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨34228955427971840,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4594752533464576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2702793462391552,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1869740141954560,[5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨28661352472145408,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (880,9894,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9894,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨34228955427971840,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4594752533464576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2702793462391552,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1869740141954560,[5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨28661352472145408,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨34228955427971840,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4594752533464576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2702793462391552,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1869740141954560,[5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨28661352472145408,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,9894,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨34228955427971840,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4594752533464576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2702793462391552,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1869740141954560,[5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨28661352472145408,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RLL : native3View.lookup (880,9894,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9894,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨34228955427971840,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4594752533464576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2702793462391552,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1869740141954560,[5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨28661352472145408,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨34228955427971840,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4594752533464576,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2702793462391552,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1869740141954560,[5, 12, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨28661352472145408,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,9894,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]

def boxR15LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]

theorem exactR15LLL : native3View.lookup (880,9906,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,9906,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨29426243115588864,[11, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26388853610086144,[7, 1, 3, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8862774810948608,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7379722501304320,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨29426243115588864,[11, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26388853610086144,[7, 1, 3, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8862774810948608,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7379722501304320,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1614540466412324)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨29426243115588864,[11, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26388853610086144,[7, 1, 3, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8862774810948608,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7379722501304320,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,9906,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B055
