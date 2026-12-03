import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0625B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨4819584710301696,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨57316559514312960,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨9921449813313280,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,1699810495857048),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨4819584710301696,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨57316559514312960,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨9921449813313280,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(62489100142917890,63078619955586927),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨4819584710301696,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨57316559514312960,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨9921449813313280,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(63078619955586927,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 0 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (625,5005,11,0) = some boxR00 := by native_decide

def boxR01 : Box := [(62489100142917890,63668139768255964),(311266461089251372,312150740808254927),(5305678314021330,5526748243772218),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-11839963420357035,-10765509032777788),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(62489100142917890,63668139768255964),(311266461089251372,312150740808254927),(5305678314021330,5526748243772218),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-11839963420357035,-10765509032777788),(2379734694199868,2549715743785573),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨20181084714908416,[5, 12, 0, 9, 6, 7, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2276764868257792,[12, 0, 9, 6, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6285750885168896,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3321781545156864,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨6772929750106112,[12, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13539124320830464,[9, 2, 10, 1, 3, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11887619470870528,[12, 0, 9, 2, 7, 10, 1, 3, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7792538482628864,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (1,3) (.branch (2,3) (.branch (2,0) .done (.branch (0,0) .done (.branch (2,1) .done .done))) .done) .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(62489100142917890,63668139768255964),(311266461089251372,312150740808254927),(5305678314021330,5526748243772218),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-11839963420357035,-10765509032777788),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(62489100142917890,63668139768255964),(311266461089251372,312150740808254927),(5305678314021330,5526748243772218),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-11839963420357035,-10765509032777788),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 1, 11, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(62489100142917890,63668139768255964),(311266461089251372,312150740808254927),(5305678314021330,5526748243772218),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6119317785085375,6799241983428195),(-11839963420357035,-10765509032777788),(2549715743785573,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (625,5008,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(62489100142917890,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(62489100142917890,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨35016352845265920,[5, 12, 0, 9, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨37041241192662016,[2, 3, 11, 4, 5, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(62489100142917890,63668139768255964),(314803579965265592,316572139403272702),(5747818173523107,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨20181084714908416,[5, 12, 0, 9, 6, 7, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2276764868257792,[12, 0, 9, 6, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6285750885168896,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3321781545156864,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨6772929750106112,[12, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13539124320830464,[9, 2, 10, 1, 3, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11887619470870528,[12, 0, 9, 2, 7, 10, 1, 3, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7792538482628864,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (625,5008,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(62489100142917890,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7530470378078088,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨11905474590788352,[2, 3, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨60152119447139584,[3, 5, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (625,5008,13,0) = some boxR03 := by native_decide

def boxR04 : Box := [(62489100142917890,63668139768255964),(314803579965265592,316572139403272702),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(62489100142917890,63668139768255964),(314803579965265592,316572139403272702),(6189958033024885,6632097892526662),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(62489100142917890,63078619955586927),(314803579965265592,316572139403272702),(6189958033024885,6632097892526662),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨56975418339328512,[9, 2, 10, 1, 3, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3256431270601728,[9, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2926613555300608,[3, 4, 12, 0, 9, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2408478484293376,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6490652388403712,[1, 11, 5, 12, 0, 9, 6, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit

def boxR04LR : Box := [(63078619955586927,63668139768255964),(314803579965265592,316572139403272702),(6189958033024885,6632097892526662),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(62489100142917890,63668139768255964),(314803579965265592,316572139403272702),(6632097892526662,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨56975418339328512,[9, 2, 10, 1, 3, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3256431270601728,[9, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2926613555300608,[3, 4, 12, 0, 9, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2408478484293376,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6490652388403712,[1, 11, 5, 12, 0, 9, 6, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (625,5009,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(62489100142917890,63668139768255964),(316572139403272702,318340698841279812),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7445133290034910,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9165845577230536),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (625,5009,9,0) = some boxR05 := by native_decide

def boxR06 : Box := [(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(6189958033024885,6632097892526662),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(62489100142917890,63078619955586927),(311266461089251372,313035020527258482),(6189958033024885,6632097892526662),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨56975418339328512,[9, 2, 10, 1, 3, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3256431270601728,[9, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2926613555300608,[3, 4, 12, 0, 9, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2408478484293376,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6490652388403712,[1, 11, 5, 12, 0, 9, 6, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(63078619955586927,63668139768255964),(311266461089251372,313035020527258482),(6189958033024885,6632097892526662),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 0 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(6632097892526662,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨56975418339328512,[9, 2, 10, 1, 3, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3256431270601728,[9, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2926613555300608,[3, 4, 12, 0, 9, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2408478484293376,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6490652388403712,[1, 11, 5, 12, 0, 9, 6, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (625,5009,12,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,5747818173523107),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def boxR07LLLL : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def boxR07LLLLL : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]

def boxR07LLLLLL : Box := [(61310060517579817,63668139768255964),(316572139403272702,317456419122276257),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]

def boxR07LLLLLLL : Box := [(61310060517579817,63668139768255964),(316572139403272702,317456419122276257),(5305678314021330,5526748243772218),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]

def ruleR07LLLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 6, 7, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR07LLLLLLL : EfficientHigh.check ruleR07LLLLLLL boxR07LLLLLLL = true := by decide +kernel

theorem areaR07LLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLLLL boxR07LLLLLLL).symm.trans geometryR07LLLLLLL) hit

def boxR07LLLLLLR : Box := [(61310060517579817,63668139768255964),(316572139403272702,317456419122276257),(5526748243772218,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]

def ruleR07LLLLLLR : FullHigh.Rule := .corner [⟨⟨24316096994186752,[12, 0, 9, 6, 2, 7, 10, 3, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨19379076220993024,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14843984955309056,[12, 0, 9, 7, 10, 3, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9831954917057024,[12, 0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1922009702591744,[12, 0, 9, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1191364323928832,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨573106923861504,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR07LLLLLLR : EfficientHigh.check ruleR07LLLLLLR boxR07LLLLLLR = true := by decide +kernel

theorem areaR07LLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLLLR boxR07LLLLLLR).symm.trans geometryR07LLLLLLR) hit

theorem areaR07LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLLLL 2 hit with left | right
  · exact areaR07LLLLLLL p w left
  · exact areaR07LLLLLLR p w right

def boxR07LLLLLR : Box := [(61310060517579817,63668139768255964),(317456419122276257,318340698841279812),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]

def ruleR07LLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR07LLLLLR : EfficientHigh.check ruleR07LLLLLR boxR07LLLLLR = true := by decide +kernel

theorem areaR07LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLLR boxR07LLLLLR).symm.trans geometryR07LLLLLR) hit

theorem areaR07LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLLL 1 hit with left | right
  · exact areaR07LLLLLL p w left
  · exact areaR07LLLLLR p w right

def boxR07LLLLR : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(3059658892542687,3399620991714097),(-2152720621883098,-1076360310941549)]

def ruleR07LLLLR : FullHigh.Rule := .corner [⟨⟨24316096994186752,[12, 0, 9, 6, 2, 7, 10, 3, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨19379076220993024,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14843984955309056,[12, 0, 9, 7, 10, 3, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9831954917057024,[12, 0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1922009702591744,[12, 0, 9, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1191364323928832,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨573106923861504,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (2,3) (.branch (2,0) (.branch (0,3) .done .done) .done) .done))

theorem geometryR07LLLLR : EfficientHigh.check ruleR07LLLLR boxR07LLLLR = true := by decide +kernel

theorem areaR07LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLR boxR07LLLLR).symm.trans geometryR07LLLLR) hit

theorem areaR07LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLL 7 hit with left | right
  · exact areaR07LLLLL p w left
  · exact areaR07LLLLR p w right

def boxR07LLLR : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,5747818173523107),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def ruleR07LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LLLR : EfficientHigh.check ruleR07LLLR boxR07LLLR = true := by decide +kernel

theorem areaR07LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLR boxR07LLLR).symm.trans geometryR07LLLR) hit

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLL 3 hit with left | right
  · exact areaR07LLLL p w left
  · exact areaR07LLLR p w right

def boxR07LLR : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5747818173523107,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨24316096994186752,[12, 0, 9, 6, 2, 7, 10, 3, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨19379076220993024,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14843984955309056,[12, 0, 9, 7, 10, 3, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9831954917057024,[12, 0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1922009702591744,[12, 0, 9, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1191364323928832,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨573106923861504,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (1,3) .done (.branch (2,3) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,6189958033024885),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨24316096994186752,[12, 0, 9, 6, 2, 7, 10, 3, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨19379076220993024,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14843984955309056,[12, 0, 9, 7, 10, 3, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9831954917057024,[12, 0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1922009702591744,[12, 0, 9, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1191364323928832,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨573106923861504,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨24316096994186752,[12, 0, 9, 6, 2, 7, 10, 3, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨19379076220993024,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14843984955309056,[12, 0, 9, 7, 10, 3, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9831954917057024,[12, 0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1922009702591744,[12, 0, 9, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1191364323928832,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨573106923861504,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (625,5017,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(318340698841279812,321877817717294032),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5612589778620239),(9518938776799473,10878787173485113),(-12173317703047177,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (625,5029,14,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR09L : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨46989087098341120,[4, 12, 0, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨25068506939586816,[0, 2, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR09RL : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR09RLL : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨46989087098341120,[4, 12, 0, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨25068506939586816,[0, 2, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit

def boxR09RLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,3) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done)))) .done) .done)

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨46989087098341120,[4, 12, 0, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨25068506939586816,[0, 2, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (625,5059,8,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def boxR10L : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (625,5112,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8872889664061817),(0,2719696793371278),(-1076360310941549,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨66345634775470336,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨5711959262457600,[0, 2, 3, 5, 12]⟩,.terminal⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (625,5112,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,0)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-538180155470775)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-538180155470775)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-538180155470775)]

def boxR12LRL : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def boxR12LRLL : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def boxR12LRLLL : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def ruleR12LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LRLLL : EfficientHigh.check ruleR12LRLLL boxR12LRLLL = true := by decide +kernel

theorem areaR12LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLL boxR12LRLLL).symm.trans geometryR12LRLLL) hit

def boxR12LRLLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def ruleR12LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLLR : EfficientHigh.check ruleR12LRLLR boxR12LRLLR = true := by decide +kernel

theorem areaR12LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLR boxR12LRLLR).symm.trans geometryR12LRLLR) hit

theorem areaR12LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLL 4 hit with left | right
  · exact areaR12LRLLL p w left
  · exact areaR12LRLLR p w right

def boxR12LRLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def boxR12LRLRL : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def ruleR12LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LRLRL : EfficientHigh.check ruleR12LRLRL boxR12LRLRL = true := by decide +kernel

theorem areaR12LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRL boxR12LRLRL).symm.trans geometryR12LRLRL) hit

def boxR12LRLRR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def boxR12LRLRRL : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def ruleR12LRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LRLRRL : EfficientHigh.check ruleR12LRLRRL boxR12LRLRRL = true := by decide +kernel

theorem areaR12LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRL boxR12LRLRRL).symm.trans geometryR12LRLRRL) hit

def boxR12LRLRRR : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,-807270233206162)]

def ruleR12LRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR12LRLRRR : EfficientHigh.check ruleR12LRLRRR boxR12LRLRRR = true := by decide +kernel

theorem areaR12LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRR boxR12LRLRRR).symm.trans geometryR12LRLRRR) hit

theorem areaR12LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRR 0 hit with left | right
  · exact areaR12LRLRRL p w left
  · exact areaR12LRLRRR p w right

theorem areaR12LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLR 4 hit with left | right
  · exact areaR12LRLRL p w left
  · exact areaR12LRLRR p w right

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRL 5 hit with left | right
  · exact areaR12LRLL p w left
  · exact areaR12LRLR p w right

def boxR12LRR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-807270233206162,-538180155470775)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 0 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-538180155470775,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (625,5112,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8995930888185340),(0,2719696793371278),(-1076360310941549,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨66739299197643264,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨5318294840284672,[0, 2, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (625,5112,7,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-538180155470775)]

def boxR14LRL : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def boxR14LRLL : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def boxR14LRLLL : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def ruleR14LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLLL : EfficientHigh.check ruleR14LRLLL boxR14LRLLL = true := by decide +kernel

theorem areaR14LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLL boxR14LRLLL).symm.trans geometryR14LRLLL) hit

def boxR14LRLLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def boxR14LRLLRL : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def ruleR14LRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLLRL : EfficientHigh.check ruleR14LRLLRL boxR14LRLLRL = true := by decide +kernel

theorem areaR14LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRL boxR14LRLLRL).symm.trans geometryR14LRLLRL) hit

def boxR14LRLLRR : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def boxR14LRLLRRL : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def ruleR14LRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLLRRL : EfficientHigh.check ruleR14LRLLRRL boxR14LRLLRRL = true := by decide +kernel

theorem areaR14LRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRRL boxR14LRLLRRL).symm.trans geometryR14LRLLRRL) hit

def boxR14LRLLRRR : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def boxR14LRLLRRRL : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]

def boxR14LRLLRRRLL : Box := [(64847179393594037,65436699206263074),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]

def ruleR14LRLLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLLRRRLL : EfficientHigh.check ruleR14LRLLRRRLL boxR14LRLLRRRLL = true := by decide +kernel

theorem areaR14LRLLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRRRLL boxR14LRLLRRRLL).symm.trans geometryR14LRLLRRRLL) hit

def boxR14LRLLRRRLR : Box := [(65436699206263074,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]

def boxR14LRLLRRRLRL : Box := [(65436699206263074,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]

def ruleR14LRLLRRRLRL : FullHigh.Rule := .corner [⟨⟨2363600411939328,[4, 12, 0, 6, 7, 1, 3]⟩,.terminal⟩,⟨⟨64731780757367552,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨4962212868621056,[0, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14LRLLRRRLRL : EfficientHigh.check ruleR14LRLLRRRLRL boxR14LRLLRRRLRL = true := by decide +kernel

theorem areaR14LRLLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRRRLRL boxR14LRLLRRRLRL).symm.trans geometryR14LRLLRRRLRL) hit

def boxR14LRLLRRRLRR : Box := [(65436699206263074,66026219018932111),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]

def ruleR14LRLLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLLRRRLRR : EfficientHigh.check ruleR14LRLLRRRLRR boxR14LRLLRRRLRR = true := by decide +kernel

theorem areaR14LRLLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRRRLRR boxR14LRLLRRRLRR).symm.trans geometryR14LRLLRRRLRR) hit

theorem areaR14LRLLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLLRRRLR 2 hit with left | right
  · exact areaR14LRLLRRRLRL p w left
  · exact areaR14LRLLRRRLRR p w right

theorem areaR14LRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLLRRRL 0 hit with left | right
  · exact areaR14LRLLRRRLL p w left
  · exact areaR14LRLLRRRLR p w right

def boxR14LRLLRRRR : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,-807270233206162)]

def ruleR14LRLLRRRR : FullHigh.Rule := .corner [⟨⟨67461253224069120,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨4596340813858816,[4, 12, 0, 6, 7, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR14LRLLRRRR : EfficientHigh.check ruleR14LRLLRRRR boxR14LRLLRRRR = true := by decide +kernel

theorem areaR14LRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRRRR boxR14LRLLRRRR).symm.trans geometryR14LRLLRRRR) hit

theorem areaR14LRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLLRRR 7 hit with left | right
  · exact areaR14LRLLRRRL p w left
  · exact areaR14LRLLRRRR p w right

theorem areaR14LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLLRR 4 hit with left | right
  · exact areaR14LRLLRRL p w left
  · exact areaR14LRLLRRR p w right

theorem areaR14LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLLR 0 hit with left | right
  · exact areaR14LRLLRL p w left
  · exact areaR14LRLLRR p w right

theorem areaR14LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLL 4 hit with left | right
  · exact areaR14LRLLL p w left
  · exact areaR14LRLLR p w right

def boxR14LRLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def boxR14LRLRL : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def ruleR14LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLRL : EfficientHigh.check ruleR14LRLRL boxR14LRLRL = true := by decide +kernel

theorem areaR14LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRL boxR14LRLRL).symm.trans geometryR14LRLRL) hit

def boxR14LRLRR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def boxR14LRLRRL : Box := [(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def ruleR14LRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLRRL : EfficientHigh.check ruleR14LRLRRL boxR14LRLRRL = true := by decide +kernel

theorem areaR14LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRL boxR14LRLRRL).symm.trans geometryR14LRLRRL) hit

def boxR14LRLRRR : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def boxR14LRLRRRL : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def ruleR14LRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLRRRL : EfficientHigh.check ruleR14LRLRRRL boxR14LRLRRRL = true := by decide +kernel

theorem areaR14LRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRRL boxR14LRLRRRL).symm.trans geometryR14LRLRRRL) hit

def boxR14LRLRRRR : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6996342021120067,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]

def boxR14LRLRRRRL : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6996342021120067,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]

def ruleR14LRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRLRRRRL : EfficientHigh.check ruleR14LRLRRRRL boxR14LRLRRRRL = true := by decide +kernel

theorem areaR14LRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRRRL boxR14LRLRRRRL).symm.trans geometryR14LRLRRRRL) hit

def boxR14LRLRRRRR : Box := [(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6996342021120067,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,-807270233206162)]

def ruleR14LRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14LRLRRRRR : EfficientHigh.check ruleR14LRLRRRRR boxR14LRLRRRRR = true := by decide +kernel

theorem areaR14LRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRRRR boxR14LRLRRRRR).symm.trans geometryR14LRLRRRRR) hit

theorem areaR14LRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRRRR 7 hit with left | right
  · exact areaR14LRLRRRRL p w left
  · exact areaR14LRLRRRRR p w right

theorem areaR14LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRRR 4 hit with left | right
  · exact areaR14LRLRRRL p w left
  · exact areaR14LRLRRRR p w right

theorem areaR14LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRR 0 hit with left | right
  · exact areaR14LRLRRL p w left
  · exact areaR14LRLRRR p w right

theorem areaR14LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLR 4 hit with left | right
  · exact areaR14LRLRL p w left
  · exact areaR14LRLRR p w right

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRL 5 hit with left | right
  · exact areaR14LRLL p w left
  · exact areaR14LRLR p w right

def boxR14LRR : Box := [(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-807270233206162,-538180155470775)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-538180155470775,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (625,5112,9,0) = some boxR14 := by native_decide

def boxR15 : Box := [(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7007327921907089,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9835479680928762),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (625,5135,11,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0625B005
