import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0369B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(207805733965835432,208247873825337209),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨43386088079332608,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨6968901689692928,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11675707680785408,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨5541895630628352,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨2762388002239232,[8, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1722612955249408,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(56593902016227524,58951981266903670),(208247873825337209,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(208247873825337209,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,1869791545442753),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨43386088079332608,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨6968901689692928,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11675707680785408,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨5541895630628352,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨2762388002239232,[8, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1722612955249408,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(56593902016227524,58951981266903670),(208247873825337209,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1869791545442753,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(56593902016227524,58951981266903670),(208247873825337209,208468943755088098),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1869791545442753,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨43386088079332608,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨6968901689692928,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11675707680785408,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨5541895630628352,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨2762388002239232,[8, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1722612955249408,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(56593902016227524,58951981266903670),(208468943755088098,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1869791545442753,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR00RRRL : Box := [(56593902016227524,58951981266903670),(208468943755088098,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1869791545442753,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(56593902016227524,58951981266903670),(208468943755088098,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1869791545442753,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨36880978247200256,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨15734346181670400,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨12679329450899456,[2, 1, 4, 6, 12, 0]⟩,.terminal⟩,⟨⟨6762940158157824,[2, 3, 4, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 3 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (369,1200,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5814130545688682,-5381801554707744),(6799241983428195,8159090380113834),(-7482164408186941,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (369,1246,8,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-5742905937437833,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6489302275488722),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (369,1246,9,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨18320630918886400,[2, 3, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨51909869560920832,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1827093558120704,[0, 2, 3, 6, 12]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (369,1246,10,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-8056560710421178,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5919981710178518,-5650891632443131),(5439393586742556,6799241983428195),(-8056560710421178,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5650891632443131),(5439393586742556,6799241983428195),(-8056560710421178,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit

def boxR04LR : Box := [(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-5919981710178518,-5650891632443131),(5439393586742556,6799241983428195),(-8056560710421178,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5650891632443131,-5381801554707744),(5439393586742556,6799241983428195),(-8056560710421178,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (369,1246,19,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(207805733965835432,208690013684838987),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(207805733965835432,208690013684838987),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(66026219018932111,75458536021636699),(207805733965835432,208690013684838987),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(679924198342819,1019886297514229),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨7604681164782848,[0, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨36056505254619392,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨28396407618525696,[0, 9, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(66026219018932111,75458536021636699),(207805733965835432,208690013684838987),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(1019886297514229,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(66026219018932111,75458536021636699),(207805733965835432,208690013684838987),(0,1768559438007110),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(1019886297514229,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit

def boxR05LRR : Box := [(66026219018932111,75458536021636699),(207805733965835432,208690013684838987),(1768559438007110,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(1019886297514229,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨7604681164782848,[0, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨36056505254619392,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨28396407618525696,[0, 9, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,75458536021636699),(207805733965835432,208690013684838987),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨7604681164782848,[0, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨36056505254619392,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨28396407618525696,[0, 9, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (369,1284,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨40362592695637504,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨28867860576412160,[0, 9, 8, 1, 6]⟩,.terminal⟩,⟨⟨2827140765878272,[0, 9, 2, 3, 6]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (369,1284,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(208247873825337209,208690013684838987),(4421398595017775,5305678314021330),(17678029156913308,19037877553598947),(-7015836482611087,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-7546338180861179),(4079545190056917,4419507289228326),(-2421810699618486,-2152720621883098)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (369,1513,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-6458161865649292,-5310700885518638),(6799241983428195,8159090380113834),(-9531060125124550,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (369,1616,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9769007271004715,-8610882487532389),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 11, 3, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (369,1626,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10552913189632048,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10552913189632048,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨18813599576823040,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25692059560924160,[10, 11, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨5514288310972928,[6, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18462722998645504,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨1353058639469056,[6, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2221864951093248,[10, 1, 6, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(70742377520284405,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10552913189632048,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10RL : Box := [(70742377520284405,75458536021636699),(206921454246831877,207805733965835432),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10552913189632048,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨18813599576823040,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25692059560924160,[10, 11, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨5514288310972928,[6, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18462722998645504,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨1353058639469056,[6, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2221864951093248,[10, 1, 6, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(70742377520284405,75458536021636699),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10552913189632048,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10RRL : Box := [(70742377520284405,75458536021636699),(207805733965835432,208247873825337209),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10552913189632048,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨18813599576823040,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25692059560924160,[10, 11, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨5514288310972928,[6, 12, 0, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18462722998645504,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨1353058639469056,[6, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2221864951093248,[10, 1, 6, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(70742377520284405,75458536021636699),(208247873825337209,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10552913189632048,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 6, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (369,2405,12,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61899580330248853,62489100142917890),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7857634913440373,-7534522176590841),(6119317785085375,6799241983428195),(-9687242798473938,-9093522090670608),(2719696793371278,2889677842956982),(-1883630544147711,-1749085505280018)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (369,2618,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,62489100142917890),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR12L : Box := [(61310060517579817,62489100142917890),(205152894808824767,206921454246831877),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 3, 1, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(61310060517579817,62489100142917890),(205152894808824767,206921454246831877),(6189958033024885,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (369,2622,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,62489100142917890),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR13L : Box := [(61310060517579817,62489100142917890),(205152894808824767,206921454246831877),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR13LL : Box := [(61310060517579817,61899580330248853),(205152894808824767,206921454246831877),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(61899580330248853,62489100142917890),(205152894808824767,206921454246831877),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def boxR13LRL : Box := [(61899580330248853,62489100142917890),(205152894808824767,206921454246831877),(5305678314021330,5747818173523107),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit

def boxR13LRR : Box := [(61899580330248853,62489100142917890),(205152894808824767,206921454246831877),(5747818173523107,6189958033024885),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 0 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,62489100142917890),(205152894808824767,206921454246831877),(6189958033024885,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (369,2622,7,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR14L : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1345450388676937)]

def boxR14LL : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1614540466412324,-1345450388676937)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1345450388676937)]

def boxR14LRL : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1614540466412324,-1345450388676937)]

def boxR14LRLL : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1614540466412324,-1345450388676937)]

def ruleR14LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLL : EfficientHigh.check ruleR14LRLL boxR14LRLL = true := by decide +kernel

theorem areaR14LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLL boxR14LRLL).symm.trans geometryR14LRLL) hit

def boxR14LRLR : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1614540466412324,-1345450388676937)]

def boxR14LRLRL : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1614540466412324,-1479995427544631)]

def boxR14LRLRLL : Box := [(61310060517579817,61899580330248853),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1614540466412324,-1479995427544631)]

def ruleR14LRLRLL : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRLL : EfficientHigh.check ruleR14LRLRLL boxR14LRLRLL = true := by decide +kernel

theorem areaR14LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRLL boxR14LRLRLL).symm.trans geometryR14LRLRLL) hit

def boxR14LRLRLR : Box := [(61899580330248853,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1614540466412324,-1479995427544631)]

def boxR14LRLRLRL : Box := [(61899580330248853,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(2719696793371278,3399620991714097),(-1614540466412324,-1479995427544631)]

def ruleR14LRLRLRL : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRLRL : EfficientHigh.check ruleR14LRLRLRL boxR14LRLRLRL = true := by decide +kernel

theorem areaR14LRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRLRL boxR14LRLRLRL).symm.trans geometryR14LRLRLRL) hit

def boxR14LRLRLRR : Box := [(61899580330248853,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1614540466412324,-1479995427544631)]

def boxR14LRLRLRRL : Box := [(61899580330248853,62489100142917890),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1614540466412324,-1479995427544631)]

def ruleR14LRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRLRRL : EfficientHigh.check ruleR14LRLRLRRL boxR14LRLRLRRL = true := by decide +kernel

theorem areaR14LRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRLRRL boxR14LRLRLRRL).symm.trans geometryR14LRLRLRRL) hit

def boxR14LRLRLRRR : Box := [(61899580330248853,62489100142917890),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1614540466412324,-1479995427544631)]

def boxR14LRLRLRRRL : Box := [(61899580330248853,62489100142917890),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3059658892542687),(-1614540466412324,-1479995427544631)]

def boxR14LRLRLRRRLL : Box := [(61899580330248853,62194340236583371),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3059658892542687),(-1614540466412324,-1479995427544631)]

def ruleR14LRLRLRRRLL : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRLRRRLL : EfficientHigh.check ruleR14LRLRLRRRLL boxR14LRLRLRRRLL = true := by decide +kernel

theorem areaR14LRLRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRLRRRLL boxR14LRLRLRRRLL).symm.trans geometryR14LRLRLRRRLL) hit

def boxR14LRLRLRRRLR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3059658892542687),(-1614540466412324,-1479995427544631)]

def boxR14LRLRLRRRLRL : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3059658892542687),(-1614540466412324,-1479995427544631)]

def ruleR14LRLRLRRRLRL : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRLRRRLRL : EfficientHigh.check ruleR14LRLRLRRRLRL boxR14LRLRLRRRLRL = true := by decide +kernel

theorem areaR14LRLRLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRLRRRLRL boxR14LRLRLRRRLRL).symm.trans geometryR14LRLRLRRRLRL) hit

def boxR14LRLRLRRRLRR : Box := [(62194340236583371,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3059658892542687),(-1614540466412324,-1479995427544631)]

def ruleR14LRLRLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR14LRLRLRRRLRR : EfficientHigh.check ruleR14LRLRLRRRLRR boxR14LRLRLRRRLRR = true := by decide +kernel

theorem areaR14LRLRLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRLRRRLRR boxR14LRLRLRRRLRR).symm.trans geometryR14LRLRLRRRLRR) hit

theorem areaR14LRLRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRLRRRLR 2 hit with left | right
  · exact areaR14LRLRLRRRLRL p w left
  · exact areaR14LRLRLRRRLRR p w right

theorem areaR14LRLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRLRRRL 0 hit with left | right
  · exact areaR14LRLRLRRRLL p w left
  · exact areaR14LRLRLRRRLR p w right

def boxR14LRLRLRRRR : Box := [(61899580330248853,62489100142917890),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(3059658892542687,3399620991714097),(-1614540466412324,-1479995427544631)]

def ruleR14LRLRLRRRR : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRLRRRR : EfficientHigh.check ruleR14LRLRLRRRR boxR14LRLRLRRRR = true := by decide +kernel

theorem areaR14LRLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRLRRRR boxR14LRLRLRRRR).symm.trans geometryR14LRLRLRRRR) hit

theorem areaR14LRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRLRRR 7 hit with left | right
  · exact areaR14LRLRLRRRL p w left
  · exact areaR14LRLRLRRRR p w right

theorem areaR14LRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRLRR 1 hit with left | right
  · exact areaR14LRLRLRRL p w left
  · exact areaR14LRLRLRRR p w right

theorem areaR14LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRLR 6 hit with left | right
  · exact areaR14LRLRLRL p w left
  · exact areaR14LRLRLRR p w right

theorem areaR14LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRL 0 hit with left | right
  · exact areaR14LRLRLL p w left
  · exact areaR14LRLRLR p w right

def boxR14LRLRR : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1479995427544631,-1345450388676937)]

def ruleR14LRLRR : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRR : EfficientHigh.check ruleR14LRLRR boxR14LRLRR = true := by decide +kernel

theorem areaR14LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRR boxR14LRLRR).symm.trans geometryR14LRLRR) hit

theorem areaR14LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLR 8 hit with left | right
  · exact areaR14LRLRL p w left
  · exact areaR14LRLRR p w right

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRL 4 hit with left | right
  · exact areaR14LRLL p w left
  · exact areaR14LRLR p w right

def boxR14LRR : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1345450388676937)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1345450388676937,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (369,2635,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR15L : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1345450388676937)]

def boxR15LL : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1614540466412324,-1345450388676937)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit

def boxR15LR : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1345450388676937)]

def boxR15LRL : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-1614540466412324,-1345450388676937)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit

def boxR15LRR : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1614540466412324,-1345450388676937)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1345450388676937,-1076360310941549)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨28508815785828352,[11, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1494658153288704,[1, 4, 12, 0, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨31745503043360000,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨6861615782097920,[8, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨3447001273352960,[1, 11, 4, 12, 0, 7, 8]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (369,2635,8,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0369B002
