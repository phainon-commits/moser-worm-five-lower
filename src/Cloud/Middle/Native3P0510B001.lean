import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0510B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,1076360310941548)]

def boxR00L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(0,1076360310941548)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 9, 6, 4, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(0,1076360310941548)]

def boxR00RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(0,1076360310941548)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 9, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(0,1076360310941548)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 9, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (510,128,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR01L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 3, 9, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR01RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR01RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨35808359274169344,[9, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨22923932368673024,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨13325302395085568,[0, 12, 3, 9, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done))

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 3, 9, 4, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 9, 4, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (510,131,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR02L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR02RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR02RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨35808359274169344,[9, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨22923932368673024,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨13325302395085568,[0, 12, 3, 9, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done))

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (510,131,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,131,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR02RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨35808359274169344,[9, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨22923932368673024,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨13325302395085568,[0, 12, 3, 9, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done))

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR02RRR : native3View.lookup (510,131,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,131,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (510,131,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR03L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 9, 6, 4, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR03RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR03RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨35808359274169344,[9, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨22923932368673024,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨13325302395085568,[0, 12, 3, 9, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done))

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (510,131,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,131,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 9, 6, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (510,131,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR04L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR04LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 9, 6, 4, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]

def boxR04LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨35808359274169344,[9, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨22923932368673024,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨13325302395085568,[0, 12, 3, 9, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done))

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (510,131,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,131,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 3, 6, 7]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (510,131,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR05LL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨39870618511745536,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨32186975526182400,[0, 12, 9, 4, 10]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR05LRL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR05LRL : native3View.lookup (510,143,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,143,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(0,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨39870618511745536,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨32186975526182400,[0, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR05RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨39870618511745536,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨32186975526182400,[0, 12, 9, 4, 10]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR05RRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR05RRL : native3View.lookup (510,143,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,143,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(0,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨39870618511745536,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨32186975526182400,[0, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (510,143,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR06LL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨39870618511745536,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨32186975526182400,[0, 12, 9, 4, 10]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR06LRL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

theorem exactR06LRL : native3View.lookup (510,143,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,143,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

theorem exactR06LRR : native3View.lookup (510,143,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,143,3,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR06RL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨39870618511745536,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨32186975526182400,[0, 12, 9, 4, 10]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

def boxR06RRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

theorem exactR06RRL : native3View.lookup (510,143,4,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,143,4,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194)]

theorem exactR06RRR : native3View.lookup (510,143,5,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,143,5,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (510,143,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,1076360310941548)]

def boxR07L : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(0,1076360310941548)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 9, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(0,1076360310941548)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (510,225,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,1076360310941548)]

def boxR08L : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(0,1076360310941548)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(0,1076360310941548)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (510,225,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR09L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR09LL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR09LLL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (510,282,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,282,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (510,282,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,282,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR09LRL : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (510,282,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,282,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR09LRR : native3View.lookup (510,282,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,282,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 6, 4, 7, 10]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (510,282,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR10L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR10LL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR10LLL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (510,282,4,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,282,4,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5, 6, 4, 7, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR10LRL : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (510,282,5,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,282,5,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(0,4305441243766194),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5, 6, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR10RL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 3, 9, 5, 6, 4, 10]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(19037877553598947,20397725950284586),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 5, 6, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (510,282,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR11L : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 9, 6, 4, 7, 10]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR11RL : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 9, 4, 6, 7, 10]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 2 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 9, 6, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (510,284,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR12L : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR12LL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR12LLL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 9, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (510,284,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,284,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(4305441243766194,8610882487532388),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 3, 5, 6, 4, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(20397725950284586,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 5, 6, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (510,284,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(0,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(0,4305441243766194)]

def boxR13LL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(0,4305441243766194)]

def boxR13LRL : Box := [(0,4716158501352293),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(0,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (510,289,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(510,289,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨43060228574484736,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨28997365463443200,[0, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (510,289,1,0) = some boxR13 := by native_decide
end FifthStrict.CloudMiddle.Native3P0510B001
