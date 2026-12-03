import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B049
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,4759469388399736),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11839963420357035),(4079545190056917,4759469388399736),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,4759469388399736),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨46398764084845568,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4996279180249344,[7, 8, 10, 1, 3, 6, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12034506355045888,[6, 0, 7, 2, 10, 3]⟩,.terminal⟩,⟨⟨8628044417787136,[6, 0, 9, 7, 8, 10, 11]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,1727,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,1768559438007110),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,1768559438007110),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def boxR01LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,1768559438007110),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,1768559438007110),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 6]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,1768559438007110),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,1768559438007110),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def boxR01RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,1768559438007110),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,1768559438007110),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,1768559438007110),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,1740,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def boxR02LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def boxR02LLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (2,3) .done .done))) .done)

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def boxR02RL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,1743,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def boxR03L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def boxR03LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def boxR03LLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(1768559438007110,3537118876014220),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,-3229080932824647)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,1743,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (2,3) .done .done))) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR04RL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,1745,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR05LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR05LLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-4305441243766195),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,1745,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(1768559438007110,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨21877140329727232,[2, 10, 1, 6, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨50180453708200704,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def boxR06RRL : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨21877140329727232,[2, 10, 1, 6, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨50180453708200704,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,1753,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 1, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨25983796230461440,[6, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7344445442081792,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1555811603347968,[3, 6, 12, 0, 2, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨37173540762036736,[3, 6, 12, 0, 8, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 0 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨25983796230461440,[6, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7344445442081792,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1555811603347968,[3, 6, 12, 0, 2, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨37173540762036736,[3, 6, 12, 0, 8, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,1766,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨5639753146049280,[6, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨52994338881312768,[10, 1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1438778471964416,[0, 8, 10, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨781509114131200,[6, 0, 9, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10697265495433728,[6, 0, 2, 8, 10, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨505948929036544,[4, 0, 9, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR08RL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def boxR08RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

theorem exactR08RLL : native3View.lookup (369,1813,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1813,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨5639753146049280,[6, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨52994338881312768,[10, 1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1438778471964416,[0, 8, 10, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨781509114131200,[6, 0, 9, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10697265495433728,[6, 0, 2, 8, 10, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨505948929036544,[4, 0, 9, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,3) .done .done))

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 0 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨5639753146049280,[6, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨52994338881312768,[10, 1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1438778471964416,[0, 8, 10, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨781509114131200,[6, 0, 9, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10697265495433728,[6, 0, 2, 8, 10, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨505948929036544,[4, 0, 9, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,3) .done (.branch (1,1) .done .done)))

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,1813,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR09LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨41295328959369984,[10, 1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨3919792229624320,[3, 6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9892896433734912,[3, 6, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6794067726924032,[6, 0, 9, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10155508688274688,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)))

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR09LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨41295328959369984,[10, 1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨3919792229624320,[3, 6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9892896433734912,[3, 6, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6794067726924032,[6, 0, 9, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10155508688274688,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)))

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨41295328959369984,[10, 1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩,⟨⟨3919792229624320,[3, 6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9892896433734912,[3, 6, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6794067726924032,[6, 0, 9, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10155508688274688,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,1816,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR10LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨2616781106585856,[6, 0, 9, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23645181737241856,[3, 6, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15985446703824896,[10, 1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23370763748134144,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6439420742141184,[1, 6, 12, 0, 2, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done .done)) .done) .done))

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def boxR10LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨2616781106585856,[6, 0, 9, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23645181737241856,[3, 6, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15985446703824896,[10, 1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23370763748134144,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6439420742141184,[1, 6, 12, 0, 2, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done) .done))

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 4 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨2616781106585856,[6, 0, 9, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23645181737241856,[3, 6, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15985446703824896,[10, 1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23370763748134144,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨6439420742141184,[1, 6, 12, 0, 2, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,1820,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨26879420605766400,[6, 0, 7, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12418439899310080,[1, 6, 12, 0, 7, 8, 10]⟩,.terminal⟩,⟨⟨9278266210430208,[6, 0, 7, 2, 8, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18631373440791296,[1, 6, 0, 2, 8, 10]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4850093881629952,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR11LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (369,1822,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1822,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 4 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨26879420605766400,[6, 0, 7, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12418439899310080,[1, 6, 12, 0, 7, 8, 10]⟩,.terminal⟩,⟨⟨9278266210430208,[6, 0, 7, 2, 8, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18631373440791296,[1, 6, 0, 2, 8, 10]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4850093881629952,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,1822,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨26879420605766400,[6, 0, 7, 8, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12418439899310080,[1, 6, 12, 0, 7, 8, 10]⟩,.terminal⟩,⟨⟨9278266210430208,[6, 0, 7, 2, 8, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18631373440791296,[1, 6, 0, 2, 8, 10]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4850093881629952,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,1822,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR13LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨32576677199428352,[10, 1, 3, 6, 12, 0, 7, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7053080613190144,[1, 6, 12, 0, 7, 8, 10]⟩,.terminal⟩,⟨⟨5849475179313920,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26578361045995520,[6, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR13LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (369,1826,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1826,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨32576677199428352,[10, 1, 3, 6, 12, 0, 7, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7053080613190144,[1, 6, 12, 0, 7, 8, 10]⟩,.terminal⟩,⟨⟨5849475179313920,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26578361045995520,[6, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,1826,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨32576677199428352,[10, 1, 3, 6, 12, 0, 7, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7053080613190144,[1, 6, 12, 0, 7, 8, 10]⟩,.terminal⟩,⟨⟨5849475179313920,[4, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26578361045995520,[6, 0, 2, 8, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,1826,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR15LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨5782533815794432,[1, 4, 0, 2, 8, 10]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34409281086090752,[10, 1, 6, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨25153908464929024,[10, 1, 3, 6, 0, 2, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6711870671113728,[10, 1, 3, 6, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def boxR15LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (369,1827,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1827,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨5782533815794432,[1, 4, 0, 2, 8, 10]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34409281086090752,[10, 1, 6, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨25153908464929024,[10, 1, 3, 6, 0, 2, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6711870671113728,[10, 1, 3, 6, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,1827,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B049
