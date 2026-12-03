import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B052
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨33671978368658944,[6, 0, 9, 7, 2, 10, 3]⟩,.terminal⟩,⟨⟨18647540615231744,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14852099986544896,[10, 1, 3, 6, 0, 2, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4885975067492352,[10, 1, 11, 6, 0, 9, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,2072,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨24785101618663424,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23066204858670336,[6, 0, 9, 7, 2, 8, 10, 1, 3]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16984762106814720,[9, 2, 8, 10, 1, 3, 6, 12, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7221525453779456,[6, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨24785101618663424,[10, 1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23066204858670336,[6, 0, 9, 7, 2, 8, 10, 1, 3]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16984762106814720,[9, 2, 8, 10, 1, 3, 6, 12, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7221525453779456,[6, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (1,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,2074,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR02LL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨23232957361373440,[6, 0, 9, 7, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨44150489335355136,[6, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4674147341199360,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR02LRL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (369,2076,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2076,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨23232957361373440,[6, 0, 9, 7, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨44150489335355136,[6, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4674147341199360,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,2076,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨23232957361373440,[6, 0, 9, 7, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨44150489335355136,[6, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4674147341199360,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,2076,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR04LL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR04LLL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 1, 4, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 3, 6]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR04RLL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

theorem exactR04RLL : native3View.lookup (369,2090,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2090,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 10, 3, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR04RRL : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

theorem exactR04RRL : native3View.lookup (369,2090,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2090,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 10, 3, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,2090,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,2124,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR06RL : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,2124,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 3, 1, 11, 4, 6]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,2149,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def boxR08L : Box := [(60131020892241743,61310060517579817),(210458573122846097,211342852841849652),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def boxR08LL : Box := [(60131020892241743,61310060517579817),(210458573122846097,211342852841849652),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def boxR08LLL : Box := [(60131020892241743,61310060517579817),(210458573122846097,211342852841849652),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7139204082599604),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (369,2160,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2160,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(60131020892241743,61310060517579817),(210458573122846097,211342852841849652),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(7139204082599604,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 1, 6]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(60131020892241743,61310060517579817),(210458573122846097,211342852841849652),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def boxR08LRL : Box := [(60131020892241743,61310060517579817),(210458573122846097,211342852841849652),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7139204082599604),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (369,2160,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2160,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(60131020892241743,61310060517579817),(210458573122846097,211342852841849652),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(7139204082599604,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (369,2160,2,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2160,2,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(60131020892241743,61310060517579817),(211342852841849652,212227132560853208),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def boxR08RL : Box := [(60131020892241743,61310060517579817),(211342852841849652,212227132560853208),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 1, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(60131020892241743,61310060517579817),(211342852841849652,212227132560853208),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def boxR08RRL : Box := [(60131020892241743,61310060517579817),(211342852841849652,212227132560853208),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7139204082599604),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (369,2160,3,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2160,3,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(60131020892241743,61310060517579817),(211342852841849652,212227132560853208),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(7139204082599604,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,2160,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63668139768255964),(210458573122846097,212227132560853208),(5747818173523107,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2287265660750792,-2152720621883098)]

def boxR09L : Box := [(62489100142917890,63668139768255964),(210458573122846097,211342852841849652),(5747818173523107,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2287265660750792,-2152720621883098)]

def boxR09LL : Box := [(62489100142917890,63668139768255964),(210458573122846097,211342852841849652),(5747818173523107,6189958033024885),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2287265660750792,-2152720621883098)]

def boxR09LLL : Box := [(62489100142917890,63668139768255964),(210458573122846097,211342852841849652),(5747818173523107,6189958033024885),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(6799241983428195,7139204082599604),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2287265660750792,-2152720621883098)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨34272887232663040,[6, 0, 9, 7, 2, 10, 3]⟩,.terminal⟩,⟨⟨6344601673660416,[4, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨31440105131604480,[9, 2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(62489100142917890,63668139768255964),(210458573122846097,211342852841849652),(5747818173523107,6189958033024885),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(7139204082599604,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2287265660750792,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(62489100142917890,63668139768255964),(210458573122846097,211342852841849652),(5747818173523107,6189958033024885),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2287265660750792,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨34272887232663040,[6, 0, 9, 7, 2, 10, 3]⟩,.terminal⟩,⟨⟨6344601673660416,[4, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨31440105131604480,[9, 2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(62489100142917890,63668139768255964),(211342852841849652,212227132560853208),(5747818173523107,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2287265660750792,-2152720621883098)]

def boxR09RL : Box := [(62489100142917890,63668139768255964),(211342852841849652,212227132560853208),(5747818173523107,6189958033024885),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2287265660750792,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 3, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(62489100142917890,63668139768255964),(211342852841849652,212227132560853208),(5747818173523107,6189958033024885),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2287265660750792,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨34272887232663040,[6, 0, 9, 7, 2, 10, 3]⟩,.terminal⟩,⟨⟨6344601673660416,[4, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨31440105131604480,[9, 2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,2164,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(210458573122846097,212227132560853208),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8341792409797002,-8072702332061615),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def boxR10L : Box := [(61310060517579817,62489100142917890),(210458573122846097,211342852841849652),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8341792409797002,-8072702332061615),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨14628548596825856,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22539163415345408,[6, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨34889882025756672,[4, 0, 9, 2, 10, 3]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,62489100142917890),(211342852841849652,212227132560853208),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8341792409797002,-8072702332061615),(2719696793371278,3399620991714097),(-2421810699618486,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) (.branch (2,3) .done .done) .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,2167,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(210458573122846097,211342852841849652),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(210458573122846097,211342852841849652),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(58951981266903670,61310060517579817),(210458573122846097,211342852841849652),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,2173,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(211342852841849652,212227132560853208),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(211342852841849652,212227132560853208),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,63668139768255964),(211342852841849652,212227132560853208),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,2179,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 6]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨40545390934039552,[6, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18944506436746752,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨9382462183991296,[6, 0, 9, 7, 2, 10, 1]⟩,.terminal⟩,⟨⟨3185234483150336,[6, 0, 9, 2, 8, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 0 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 6]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,2183,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨40545390934039552,[6, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18944506436746752,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨9382462183991296,[6, 0, 9, 7, 2, 10, 1]⟩,.terminal⟩,⟨⟨3185234483150336,[6, 0, 9, 2, 8, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) (.branch (1,1) (.branch (0,3) (.branch (1,0) .done (.branch (2,3) .done .done)) .done) .done) .done))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,2183,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR15LLL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨40545390934039552,[6, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18944506436746752,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨9382462183991296,[6, 0, 9, 7, 2, 10, 1]⟩,.terminal⟩,⟨⟨3185234483150336,[6, 0, 9, 2, 8, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 0 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 10, 3, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,2183,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B052
