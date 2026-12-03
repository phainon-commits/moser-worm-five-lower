import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LL : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨26998653377677568,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24601781725217536,[4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15538480526017280,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4918678409015552,[12, 0, 9, 7, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 6 true (.side 0 true) (.cut 3 6 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LRL : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (369,820,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,820,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRR : native3View.lookup (369,820,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,820,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨26998653377677568,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24601781725217536,[4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15538480526017280,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4918678409015552,[12, 0, 9, 7, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 6 true (.side 0 true) (.cut 3 6 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,820,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 5, 6, 12]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨26998653377677568,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24601781725217536,[4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15538480526017280,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4918678409015552,[12, 0, 9, 7, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 6 true (.side 0 true) (.cut 3 6 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,820,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR02LRL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (369,825,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,825,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (369,825,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,825,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR02RRL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (369,825,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,825,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (369,825,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,825,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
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

theorem source_R02 : hybridView.lookup (369,825,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR03LRL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨29261384907941376,[6, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18706861120309248,[1, 6, 12, 0, 9, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17575722599385088,[8, 1, 11, 6, 12, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6513625410292224,[7, 2, 10, 1, 4, 6, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (369,825,4,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,825,4,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨29261384907941376,[6, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18706861120309248,[1, 6, 12, 0, 9, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17575722599385088,[8, 1, 11, 6, 12, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6513625410292224,[7, 2, 10, 1, 4, 6, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,1) .done (.branch (1,3) .done .done)))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,825,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(0,1768559438007110),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (369,825,5,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,825,5,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,825,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR05LL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (369,825,6,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,825,6,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05LLR : native3View.lookup (369,825,7,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,825,7,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (369,825,8,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,825,8,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR05RLR : native3View.lookup (369,825,9,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,825,9,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (369,825,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨29261384907941376,[6, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18706861120309248,[1, 6, 12, 0, 9, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17575722599385088,[8, 1, 11, 6, 12, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6513625410292224,[7, 2, 10, 1, 4, 6, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,1) .done (.branch (1,3) .done .done)))

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (369,825,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(0,3537118876014220),(10878787173485113,13598483966856391),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨4653980159900160,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨42665674683616768,[1, 6, 12, 0, 9, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24737939194411008,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨4653980159900160,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨42665674683616768,[1, 6, 12, 0, 9, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24737939194411008,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (369,827,0,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,827,0,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨4653980159900160,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨42665674683616768,[1, 6, 12, 0, 9, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24737939194411008,[0, 2, 8, 1, 6]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done)))) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,827,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(0,3537118876014220),(10878787173485113,13598483966856391),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨4653980159900160,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨42665674683616768,[1, 6, 12, 0, 9, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24737939194411008,[0, 2, 8, 1, 6]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RLL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨4653980159900160,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨42665674683616768,[1, 6, 12, 0, 9, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24737939194411008,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (369,827,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,827,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨4653980159900160,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨42665674683616768,[1, 6, 12, 0, 9, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24737939194411008,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RRR : native3View.lookup (369,827,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,827,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,827,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09LL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09LLL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (369,830,1,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,830,1,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09LRL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09LRL : native3View.lookup (369,830,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,830,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09RLL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (369,830,3,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,830,3,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RRL : native3View.lookup (369,830,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,830,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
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

theorem source_R09 : hybridView.lookup (369,830,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨33789405064101888,[1, 6, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6609326610141184,[0, 7, 2, 3, 6]⟩,.terminal⟩,⟨⟨25073039113070592,[2, 3, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6585823250614272,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR10RRL : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨33789405064101888,[1, 6, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6609326610141184,[0, 7, 2, 3, 6]⟩,.terminal⟩,⟨⟨25073039113070592,[2, 3, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6585823250614272,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (369,842,0,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,842,0,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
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

theorem source_R10 : hybridView.lookup (369,842,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨19710036548394496,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨10304716520166400,[1, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩,⟨⟨42042840969367040,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11LRL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR11LRL : native3View.lookup (369,849,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,849,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨19710036548394496,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨10304716520166400,[1, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩,⟨⟨42042840969367040,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,849,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨19710036548394496,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨10304716520166400,[1, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩,⟨⟨42042840969367040,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LRL : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR12LRL : native3View.lookup (369,849,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,849,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨19710036548394496,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨10304716520166400,[1, 6, 12, 0, 9, 7, 2]⟩,.terminal⟩,⟨⟨42042840969367040,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done))

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,62489100142917890),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,849,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 1, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13RRL : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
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

theorem source_R13 : hybridView.lookup (369,853,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLL : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(62489100142917890,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 6, 12]⟩,.terminal⟩] .done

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

theorem source_R14 : hybridView.lookup (369,853,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16998104958570488,17338067057741898),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16998104958570488,17338067057741898),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16998104958570488,17338067057741898),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16998104958570488,17338067057741898),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(16998104958570488,17338067057741898),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RRL : Box := [(61310060517579817,63668139768255964),(209574293403842542,210458573122846097),(3537118876014220,5305678314021330),(16998104958570488,17338067057741898),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(61310060517579817,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16998104958570488,17338067057741898),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,855,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B028
