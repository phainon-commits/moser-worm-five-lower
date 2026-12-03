import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨50866939620579072,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10182580655025152,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4849082032175360,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6158991730148352,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 4, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR00RRL : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR00RRL : native3View.lookup (369,902,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,902,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (369,902,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,902,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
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

theorem source_R00 : hybridView.lookup (369,902,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨50866939620579072,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10182580655025152,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4849082032175360,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6158991730148352,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR01RRL : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (369,902,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,902,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (369,902,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,902,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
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

theorem source_R01 : hybridView.lookup (369,902,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨50866939620579072,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10182580655025152,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4849082032175360,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6158991730148352,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (369,902,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,902,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02RLR : native3View.lookup (369,902,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,902,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (369,902,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨50866939620579072,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10182580655025152,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4849082032175360,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6158991730148352,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (369,902,6,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,902,6,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR03RLR : native3View.lookup (369,902,7,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,902,7,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR03RRL : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR03RRL : native3View.lookup (369,902,8,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,902,8,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(60131020892241743,61310060517579817),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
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

theorem source_R03 : hybridView.lookup (369,902,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR04LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (369,917,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,917,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (369,917,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,917,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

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

def boxR04R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR04RL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (369,917,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,917,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 0 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (369,917,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,917,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,917,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR05RL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (369,917,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,917,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (369,917,5,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,917,5,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 0 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,917,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR06RL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (369,917,6,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,917,6,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 0 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (369,917,7,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,917,7,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,917,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RLL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RLL : native3View.lookup (369,918,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,918,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (369,918,5,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,918,5,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (369,918,6,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,918,6,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (369,918,7,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,918,7,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : hybridView.lookup (369,918,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done))

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RLL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 5, 6, 12]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (369,918,8,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,918,8,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RRL : native3View.lookup (369,918,9,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,918,9,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RRR : native3View.lookup (369,918,10,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,918,10,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,918,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 6]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR09RL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 0 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 0 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,921,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR10LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 0 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 0 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR10RL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 0 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 0 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,921,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,679924198342819),(-4305441243766195,0)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,679924198342819),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,679924198342819),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,679924198342819),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (369,927,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,927,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,679924198342819),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨33585131543243520,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨5897635406257408,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨3258908200358400,[0, 8, 1, 3, 6]⟩,.terminal⟩,⟨⟨3010588843651072,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨6105982733531136,[0, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨20199347310886400,[0, 9, 8, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done)))

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,679924198342819),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,679924198342819),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (369,927,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,927,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,679924198342819),(-4305441243766195,-2152720621883098)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨33585131543243520,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨5897635406257408,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨3258908200358400,[0, 8, 1, 3, 6]⟩,.terminal⟩,⟨⟨3010588843651072,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨6105982733531136,[0, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨20199347310886400,[0, 9, 8, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done)))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 0 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR11RL : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,679924198342819),(-2152720621883098,0)]

def boxR11RLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,679924198342819),(-2152720621883098,0)]

theorem exactR11RLL : native3View.lookup (369,927,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,927,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,679924198342819),(-2152720621883098,0)]

theorem exactR11RLR : native3View.lookup (369,927,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,927,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 0 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def boxR11RRL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (369,927,4,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,927,4,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 0 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,927,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR12L : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR12LL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR12LLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (369,928,3,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,928,3,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (369,928,4,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,928,4,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR12LRL : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (369,928,5,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,928,5,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (369,928,6,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,928,6,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 0 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR12RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR12RLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (369,928,7,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,928,7,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (369,928,8,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,928,8,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,928,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR13LL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR13LLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR13LLL : native3View.lookup (369,928,12,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,928,12,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR13LLR : native3View.lookup (369,928,13,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,928,13,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR13LRL : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR13LRL : native3View.lookup (369,928,14,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,928,14,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨26221467655359488,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨21566043953359872,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨15217714924244736,[8, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4373788108017408,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨2740752859200256,[1, 6, 12, 0, 7, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1937826537746176,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) .done .done)))

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 0 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR13RLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR13RLR : native3View.lookup (369,928,15,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,928,15,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨26221467655359488,[6, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨21566043953359872,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨15217714924244736,[8, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4373788108017408,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨2740752859200256,[1, 6, 12, 0, 7, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1937826537746176,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) .done .done)))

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
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,928,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨8591268310686720,[0, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨8387843706833664,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨10106116986895872,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨474300161840640,[0, 2, 1, 3, 6]⟩,.terminal⟩,⟨⟨6605757430410496,[8, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33541587612014848,[1, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4350719829245696,[0, 8, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (369,929,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,929,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨8591268310686720,[0, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨8387843706833664,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨10106116986895872,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨474300161840640,[0, 2, 1, 3, 6]⟩,.terminal⟩,⟨⟨6605757430410496,[8, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33541587612014848,[1, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4350719829245696,[0, 8, 10, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨8591268310686720,[0, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨8387843706833664,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨10106116986895872,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨474300161840640,[0, 2, 1, 3, 6]⟩,.terminal⟩,⟨⟨6605757430410496,[8, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33541587612014848,[1, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4350719829245696,[0, 8, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,929,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR15LL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR15LLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR15LLL : native3View.lookup (369,929,1,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,929,1,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR15LLR : native3View.lookup (369,929,2,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,929,2,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨8591268310686720,[0, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨8387843706833664,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨10106116986895872,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨474300161840640,[0, 2, 1, 3, 6]⟩,.terminal⟩,⟨⟨6605757430410496,[8, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33541587612014848,[1, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4350719829245696,[0, 8, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 0 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def boxR15RLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR15RLL : native3View.lookup (369,929,3,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,929,3,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (369,929,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,929,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨8591268310686720,[0, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨8387843706833664,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨10106116986895872,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨474300161840640,[0, 2, 1, 3, 6]⟩,.terminal⟩,⟨⟨6605757430410496,[8, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33541587612014848,[1, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4350719829245696,[0, 8, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,929,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B030
