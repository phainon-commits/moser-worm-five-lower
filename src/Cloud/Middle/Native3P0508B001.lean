import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0508B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨41731600465817344,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨18473149404352768,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨9162070659487488,[0, 2, 12, 3, 4]⟩,.terminal⟩,⟨⟨2690773508270336,[2, 3, 1, 4, 10, 0]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 5, 6, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (508,43,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 5, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 5, 6, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (508,43,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (508,43,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨41731600465817344,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨18473149404352768,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨9162070659487488,[0, 2, 12, 3, 4]⟩,.terminal⟩,⟨⟨2690773508270336,[2, 3, 1, 4, 10, 0]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 5, 6, 4, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 5, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (508,43,6,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR04L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR04LL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨68196637162673408,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨3860956875254528,[0, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR04RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨68196637162673408,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨3860956875254528,[0, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 5, 6, 4, 10]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (508,44,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR05LL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨68196637162673408,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨3860956875254528,[0, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 5, 4, 10]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done))

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (508,44,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06LL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06LLL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨68196637162673408,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨3860956875254528,[0, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR06LLR : native3View.lookup (508,44,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,44,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 5, 6, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR06RLL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨68196637162673408,[1, 4, 10, 0, 2, 12]⟩,.terminal⟩,⟨⟨3860956875254528,[0, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR06RLR : native3View.lookup (508,44,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,44,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 5, 6, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (508,44,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR07L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR07LL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR07RL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 5, 6]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 5, 6, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (508,44,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08LL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08LLL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR08LLL : native3View.lookup (508,58,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08LRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR08LRL : native3View.lookup (508,58,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 4]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done))

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 4 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08RLL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 4, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done)))

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08RRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR08RRL : native3View.lookup (508,58,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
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

theorem source_R08 : hybridView.lookup (508,58,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09LL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09LLL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 6]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 4]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09LRL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR09LRL : native3View.lookup (508,58,3,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,3,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 4]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09RL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 4, 6, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09RRL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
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

theorem source_R09 : hybridView.lookup (508,58,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10LL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10LLL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR10LLL : native3View.lookup (508,58,4,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,4,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 6, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10LRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR10LRL : native3View.lookup (508,58,5,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,5,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 6, 7]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RLL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 4, 6, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4, 6, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR10RRL : native3View.lookup (508,58,6,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,6,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 6, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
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

theorem source_R10 : hybridView.lookup (508,58,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11LL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11LLL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 6]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11LRL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR11LRL : native3View.lookup (508,58,7,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,7,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RLL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 4, 6, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 1, 4, 6, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RRL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (508,58,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12LL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12LLL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR12LLL : native3View.lookup (508,58,8,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,8,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 6, 4]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12LRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 9, 5, 6, 4, 10]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 5, 6, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 4 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12RLL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR12RLL : native3View.lookup (508,58,9,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,9,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR12RLR : native3View.lookup (508,58,10,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,10,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12RRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR12RRL : native3View.lookup (508,58,11,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,11,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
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

theorem source_R12 : hybridView.lookup (508,58,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13LL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 6, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 5, 6, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,3) .done .done))

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13RLL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR13RLL : native3View.lookup (508,58,12,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,12,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 3, 5, 6, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,3) (.branch (2,1) (.branch (1,0) (.branch (1,1) (.branch (0,1) .done .done) (.branch (0,0) (.branch (2,0) .done .done) .done)) .done) .done) .done))

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (508,58,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14LL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14LLL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR14LLL : native3View.lookup (508,58,13,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,13,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 5, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RLL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR14RLL : native3View.lookup (508,58,14,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,14,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RRL : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR14RRL : native3View.lookup (508,58,15,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,15,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 5, 6, 7]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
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

theorem source_R14 : hybridView.lookup (508,58,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15LL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15LLL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR15LLL : native3View.lookup (508,58,16,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,16,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 5, 6, 4, 10]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) (.branch (1,0) (.branch (0,1) .done .done) .done) .done))

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RLL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR15RLL : native3View.lookup (508,58,17,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,17,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RRL : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR15RRL : native3View.lookup (508,58,18,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(508,58,18,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 3, 5, 6]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (508,58,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0508B001
