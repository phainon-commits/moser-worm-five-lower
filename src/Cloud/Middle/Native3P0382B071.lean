import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B071
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR00L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR00LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR00LRL : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,10763603109415485),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,8397,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,10611356628042660),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,1614540466412322)]

def boxR01L : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,1614540466412322)]

def boxR01LL : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,1614540466412322)]

def boxR01LLL : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(6458161865649291,7534522176590839),(0,679924198342819),(1076360310941548,1614540466412322)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(0,679924198342819),(1076360310941548,1614540466412322)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,1614540466412322)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,1614540466412322)]

def boxR01RL : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,1614540466412322)]

def boxR01RLL : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(6458161865649291,7534522176590839),(0,679924198342819),(1076360310941548,1614540466412322)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(0,679924198342819),(1076360310941548,1614540466412322)]

theorem exactR01RLR : native3View.lookup (382,8407,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8407,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,1614540466412322)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,8407,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,10611356628042660),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,679924198342819),(1614540466412322,2152720621883097)]

def boxR02L : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,679924198342819),(1614540466412322,2152720621883097)]

def boxR02LL : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,679924198342819),(1614540466412322,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨27308624182210048,[11, 4, 7, 0, 9, 8, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5639921404781568,[0, 9, 8, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28378341722178816,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10730706728757504,[8, 1, 11, 4, 7, 0, 9]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(0,679924198342819),(1614540466412322,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (2,3) .done .done) .done) .done))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(10611356628042660,12379916066049770),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,679924198342819),(1614540466412322,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨27308624182210048,[11, 4, 7, 0, 9, 8, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5639921404781568,[0, 9, 8, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28378341722178816,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10730706728757504,[8, 1, 11, 4, 7, 0, 9]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,8408,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR03LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR03RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 7 true (.side 8 true) (.cut 3 6 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,8423,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR04RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR04RRL : native3View.lookup (382,8423,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8423,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(10611356628042660,12379916066049770),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (382,8423,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,16998104958570488),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,16998104958570488),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR05LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(16318180760227669,16998104958570488),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,16998104958570488),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR05LRL : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,16998104958570488),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR05LRL : native3View.lookup (382,8432,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8432,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,16998104958570488),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done (.branch (1,1) .done .done)) .done)

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,16998104958570488),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,8432,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR06LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨21986998143417088,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨50070595894510848,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR06LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR06LRL : native3View.lookup (382,8493,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8493,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨21986998143417088,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨50070595894510848,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨21986998143417088,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨50070595894510848,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,8493,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR07RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR07RLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR07RLL : native3View.lookup (382,8514,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8514,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨44203678476653312,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8973621354720256,[0, 9, 2, 3, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3380817393800192,[6, 4, 0, 9, 2, 5, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5370479159716608,[4, 0, 9, 8, 2, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5082734777534208,[0, 9, 2, 10, 3, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5046262875503360,[4, 0, 9, 8, 10, 3, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR07RRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR07RRL : native3View.lookup (382,8514,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8514,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨44203678476653312,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8973621354720256,[0, 9, 2, 3, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3380817393800192,[6, 4, 0, 9, 2, 5, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5370479159716608,[4, 0, 9, 8, 2, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5082734777534208,[0, 9, 2, 10, 3, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5046262875503360,[4, 0, 9, 8, 10, 3, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,8514,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR08RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR08RLL : native3View.lookup (382,8514,2,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8514,2,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨44203678476653312,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8973621354720256,[0, 9, 2, 3, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3380817393800192,[6, 4, 0, 9, 2, 5, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5370479159716608,[4, 0, 9, 8, 2, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5082734777534208,[0, 9, 2, 10, 3, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5046262875503360,[4, 0, 9, 8, 10, 3, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,8514,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,3) .done .done) .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR09RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR09RLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (382,8528,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8528,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(5381801554707742,6458161865649291),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨29874070752108032,[0, 2, 3, 6, 4]⟩,.terminal⟩,⟨⟨15433096482720000,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨7494226905858304,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨19256199897241600,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨29874070752108032,[0, 2, 3, 6, 4]⟩,.terminal⟩,⟨⟨15433096482720000,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨7494226905858304,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨19256199897241600,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) .done .done) .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,8528,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR10LL : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(6458161865649291,7534522176590839),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR10LLL : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(6458161865649291,7534522176590839),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(1359848396685639,2039772595028458),(1076360310941548,2152720621883097)]

theorem exactR10LLL : native3View.lookup (382,8542,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8542,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(6458161865649291,7534522176590839),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(2039772595028458,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR10LLR : native3View.lookup (382,8542,2,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8542,2,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(6458161865649291,7534522176590839),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨39169000873833728,[8, 3, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨32888593164094208,[0, 2, 5, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨39169000873833728,[8, 3, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨32888593164094208,[0, 2, 5, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,8542,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(130873398412526144,132641957850533254),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(130873398412526144,132641957850533254),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR11LL : Box := [(9432317002704587,11790396253380733),(130873398412526144,132641957850533254),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(7534522176590839,8610882487532388),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR11LLL : Box := [(9432317002704587,11790396253380733),(130873398412526144,132641957850533254),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(7534522176590839,8610882487532388),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(1359848396685639,2039772595028458),(1076360310941548,2152720621883097)]

theorem exactR11LLL : native3View.lookup (382,8543,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8543,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(9432317002704587,11790396253380733),(130873398412526144,132641957850533254),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(7534522176590839,8610882487532388),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(2039772595028458,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR11LLR : native3View.lookup (382,8543,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8543,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,11790396253380733),(130873398412526144,132641957850533254),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(7534522176590839,8610882487532388),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,11790396253380733),(130873398412526144,132641957850533254),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,8543,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR12L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR12LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR12LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR12LLL : native3View.lookup (382,8604,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8604,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,8604,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR13L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR13LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,8604,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR14RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR14RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR14RLL : native3View.lookup (382,8620,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8620,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,8620,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR15RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR15RLL : native3View.lookup (382,8699,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8699,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def boxR15RRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR15RRL : native3View.lookup (382,8699,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8699,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,8699,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B071
